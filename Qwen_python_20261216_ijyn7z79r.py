#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
JLauncher v5.1.0 — MINECRAFT (legacy 1.x + новая схема 26.x) + FORGE/VANILLA

Сеть:      каскад зеркал по репутации, SHA1 каждого файла, стриминг на диск,
           DNS-бан, 6 потоков, встроенный Java-runtime Mojang отключён.
Версии:    id резолвится через манифест, Java берётся из javaVersion.majorVersion.
Папка:     рабочая директория выбирается в UI, перенос скачанного на другой диск.
Канал:     подписанный манифест управляет новостями, сборками, модами и версией.
Админ:     пароль в конфиге, ключ восстановления, скрытый вход, редактор новостей.

CLI: --admin | --reset-admin | --show-recovery
"""
import json, logging, os, platform, shutil, subprocess, sys, threading, time, zipfile
import hashlib, hmac, random, uuid, re, ssl, warnings, importlib, pkgutil, secrets
from datetime import datetime
from pathlib import Path
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import webbrowser
import urllib3

# =========================================================================
#  СЕТЕВОЙ СЛОЙ
# =========================================================================
try:
    ssl._create_default_https_context = ssl._create_unverified_context
except Exception:
    pass
urllib3.disable_warnings()
warnings.filterwarnings("ignore", module="urllib3.connectionpool")

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"}
BMCL = "https://bmclapi2.bangbang93.com"
LIB_MIRRORS = [BMCL + "/maven/",
               "https://maven.aliyun.com/repository/central/",
               "https://repo.huaweicloud.com/repository/maven/",
               "https://repo1.maven.org/maven2/"]
ASSET_MIRRORS = [BMCL + "/assets/", "https://resources.download.minecraft.net/"]
META_FRESH = ("launchermeta.mojang.com", "piston-meta.mojang.com")
META_HEAVY = ("piston-data.mojang.com", "launcher.mojang.com")
MANIFEST_URL = "https://launchermeta.mojang.com/mc/game/version_manifest_v2.json"

_dl = requests.Session()
_dl.verify = False
_dl.headers.update(UA)
_dl._jl_internal = True
_ad = HTTPAdapter(pool_connections=24, pool_maxsize=24, max_retries=0)
_dl.mount("https://", _ad)
_dl.mount("http://", _ad)

_mstats = {}
_mlock = threading.Lock()
FAIL_STREAK_BLOCK = 4
BLOCK_SECONDS = 90
DNS_BLOCK_SECONDS = 180
_dl_stats = {"ok": 0, "fail": 0, "bytes": 0}


def _host(u):
    try:
        return u.split("/")[2]
    except Exception:
        return u


def _order(cands):
    now = time.time()
    with _mlock:
        alive, banned = [], []
        for u in cands:
            st = _mstats.get(_host(u))
            (banned if (st and st[2] > now) else alive).append(u)
        alive.sort(key=lambda u: -(_mstats.get(_host(u), [0, 0, 0])[0]
                                   - 2 * _mstats.get(_host(u), [0, 0, 0])[1]))
    return alive + banned


def _report(u, result):
    if result is None:
        return
    with _mlock:
        st = _mstats.setdefault(_host(u), [0, 0, 0.0])
        if result:
            st[0] += 1; st[1] = 0; st[2] = 0.0
        else:
            st[1] += 1
            if st[1] >= FAIL_STREAK_BLOCK:
                st[2] = time.time() + BLOCK_SECONDS


def _is_dns_error(e):
    s = str(e)
    return "getaddrinfo" in s or "NameResolutionError" in s or "11001" in s


def _ban_dns(u):
    with _mlock:
        st = _mstats.setdefault(_host(u), [0, 0, 0.0])
        st[1] += 1
        st[2] = time.time() + DNS_BLOCK_SECONDS


def _meta_candidates(url):
    if not url:
        return [url]
    for h in META_FRESH:
        if h in url:
            return _order([url, url.replace(h, "bmclapi2.bangbang93.com")])
    for h in META_HEAVY:
        if h in url:
            return _order([url.replace(h, "bmclapi2.bangbang93.com"), url])
    return [url]


_orig_session_request = requests.Session.request


def _session_request(self, method, url, **kw):
    kw.setdefault("verify", False)
    kw.setdefault("timeout", (10, 60))
    h = dict(UA); h.update(kw.get("headers") or {}); kw["headers"] = h
    if getattr(self, "_jl_internal", False):
        return _orig_session_request(self, method, url, **kw)
    last = None
    for u in _meta_candidates(url):
        try:
            r = _orig_session_request(self, method, u, **kw)
            if r.status_code < 400:
                _report(u, True)
                return r
            _report(u, None)
            last = r
        except Exception as e:
            _ban_dns(u) if _is_dns_error(e) else _report(u, False)
            last = e
    if isinstance(last, Exception):
        raise last
    return last


requests.Session.request = _session_request

http_session = requests.Session()
http_session.verify = False
http_session.headers.update(UA)
_retry = Retry(total=3, connect=1, read=2, backoff_factor=0.6,
               status_forcelist=[429, 500, 502, 503, 504])
_ha = HTTPAdapter(pool_connections=32, pool_maxsize=32, max_retries=_retry)
http_session.mount("https://", _ha)
http_session.mount("http://", _ha)


def ensure_package(package, import_name=None):
    if import_name is None:
        import_name = package
    try:
        __import__(import_name)
    except ImportError:
        subprocess.check_call([sys.executable, "-m", "pip", "install", package],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        __import__(import_name)


ensure_package("minecraft-launcher-lib", "minecraft_launcher_lib")
ensure_package("customtkinter")
ensure_package("pypresence")

import customtkinter as ctk
import tkinter as tk
from tkinter import filedialog
from pypresence import Presence
import minecraft_launcher_lib
from minecraft_launcher_lib import _helper, install as _mll_install

# =========================================================================
#  КОНСТАНТЫ
# =========================================================================
LAUNCHER_NAME = "JLauncher"
LAUNCHER_VERSION = "5.1.0"
DISCORD_CLIENT_ID = "123456789012345678"          # ВСТАВЬ СВОЙ ID
ADMIN_PASSWORD_SHA256 = "0a43363b039e6c841836d2ed352110099ecce3a1d9c7636c6e8091514cf8c2ea"  # JLauncher2026!
UPDATE_KEY = b"JLauncher_Channel_Signing_Key_2026_CHANGE_ME"   # совпадает с publish.py

ADMIN_TRIGGER_CLICKS = 5
ADMIN_TRIGGER_WINDOW = 3.0
ADMIN_TRIGGER_HOTKEY = "<Control-Shift-Key-A>"
_RECOVERY_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

BASE_DIR = Path(sys.executable).parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent
BOOTSTRAP = BASE_DIR / "jlauncher_paths.json"
SPACE_FOR_INSTALL = 3 * 1024 ** 3
SPACE_FOR_LAUNCH = 200 * 1024 ** 2
DOWNLOAD_WORKERS = 6
MANIFEST_TTL = 1800
CHANNEL_TTL = 600
USE_MOJANG_RUNTIME = False

ENCRYPTION_KEY = b"JLauncher_Secure_Vault_Key_2025_XOR"
WHITELIST_HASH_KEY = hashlib.sha256(ENCRYPTION_KEY + b"JLauncher_Whitelist_HMAC_v2").digest()
NO_WINDOW_FLAG = getattr(subprocess, "CREATE_NO_WINDOW", 0)


class Paths:
    def __init__(self):
        self.work = BASE_DIR
        try:
            if BOOTSTRAP.exists():
                w = json.loads(BOOTSTRAP.read_text(encoding="utf-8")).get("work_dir")
                if w and Path(w).anchor:
                    self.work = Path(w)
        except Exception:
            pass
        self.rebuild()

    def rebuild(self):
        w = self.work
        self.data = w / ".jlauncher"
        self.game = w / ".minecraft"
        self.config = self.data / "launcher_config.json"
        self.logs = self.data / "logs"
        self.game_logs = self.logs / "game_logs"
        self.deps_logs = self.logs / "deps_logs"
        self.news = self.data / "news_history.json"
        self.news_export = self.data / "news_export.json"
        self.mods_export = self.data / "mods_export.json"
        self.java = self.data / "java"
        self.cache = self.data / "cache"
        self.manifest = self.cache / "version_manifest.json"
        self.channel = self.cache / "channel.json"
        self.updates = self.data / "updates"
        self.vault = self.data / "vault"
        self.archive = self.data / "mods_archive"
        self.whitelist = self.data / "mods_whitelist.json"
        self.mods = self.game / "mods"
        self.mods_hidden = self.game / ".mods_backup"

    def save_work(self, new_work):
        self.work = Path(new_work)
        self.rebuild()
        try:
            BOOTSTRAP.write_text(json.dumps({"work_dir": str(self.work)}, indent=2), encoding="utf-8")
        except Exception:
            pass

    def ensure(self):
        for d in [self.data, self.game, self.logs, self.game_logs, self.deps_logs,
                  self.cache, self.vault, self.archive, self.java, self.updates]:
            d.mkdir(parents=True, exist_ok=True)


P = Paths()


def disk_free(path):
    p = Path(path)
    for cand in [p] + list(p.parents):
        if cand.exists():
            try:
                return shutil.disk_usage(cand).free
            except Exception:
                break
    return -1


def fmt_gb(n):
    return f"{n / 1024 ** 3:.1f} ГБ" if n >= 0 else "неизвестно"


def setup_logging():
    P.ensure()
    try:
        if sys.stdout: sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        if sys.stderr: sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    lg = logging.getLogger(LAUNCHER_NAME)
    lg.setLevel(logging.INFO)
    lg.handlers.clear()
    fmt = logging.Formatter("%(asctime)s [%(levelname)s] %(message)s")
    fh = logging.FileHandler(P.logs / f"launcher_{datetime.now().strftime('%Y%m%d')}.log",
                             encoding="utf-8", mode="a")
    fh.setFormatter(fmt)
    sh = logging.StreamHandler(sys.stdout)
    sh.setFormatter(fmt)
    lg.addHandler(fh); lg.addHandler(sh)
    logging.getLogger("urllib3").setLevel(logging.ERROR)
    return lg


logger = setup_logging()


def rebind_logging():
    for h in list(logger.handlers):
        if isinstance(h, logging.FileHandler):
            try:
                h.close()
            except Exception:
                pass
            logger.removeHandler(h)
    fh = logging.FileHandler(P.logs / f"launcher_{datetime.now().strftime('%Y%m%d')}.log",
                             encoding="utf-8", mode="a")
    fh.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s"))
    logger.addHandler(fh)


def cleanup_old_logs(days=14):
    cutoff = time.time() - days * 86400
    removed = 0
    for folder, pattern in [(P.logs, "launcher_*.log"), (P.game_logs, "game_*.log"),
                            (P.deps_logs, "missing_deps_*.txt")]:
        try:
            for f in folder.glob(pattern):
                if f.stat().st_mtime < cutoff:
                    f.unlink(); removed += 1
        except OSError:
            pass
    if removed:
        logger.info(f"🧹 Ротация логов: {removed}")


cleanup_old_logs()


def open_file_explorer(path):
    try:
        Path(path).mkdir(parents=True, exist_ok=True)
        if platform.system() == "Windows":
            os.startfile(str(path))
        elif platform.system() == "Darwin":
            subprocess.Popen(["open", str(path)])
        else:
            subprocess.Popen(["xdg-open", str(path)])
    except Exception as e:
        logger.error(f"Не открыть {path}: {e}")


def load_config():
    if P.config.exists():
        try:
            return json.loads(P.config.read_text(encoding="utf-8"))
        except Exception as e:
            logger.error(f"Конфиг: {e}")
    return {}


def save_config(cfg):
    try:
        P.config.parent.mkdir(parents=True, exist_ok=True)
        P.config.write_text(json.dumps(cfg, indent=2, ensure_ascii=False), encoding="utf-8")
    except Exception as e:
        logger.error(f"Запись конфига: {e}")


# ---------- админ-доступ ----------
def admin_hash():
    return load_config().get("admin_password_sha256") or ADMIN_PASSWORD_SHA256


def admin_check(pwd):
    if not pwd:
        return False
    if hmac.compare_digest(hashlib.sha256(pwd.encode("utf-8")).hexdigest(), admin_hash()):
        return True
    key = load_config().get("admin_recovery_key") or ""
    return bool(key) and hmac.compare_digest(pwd.strip().upper(), key)


def admin_set(pwd):
    cfg = load_config()
    cfg["admin_password_sha256"] = hashlib.sha256(pwd.encode("utf-8")).hexdigest()
    save_config(cfg)


def recovery_key():
    cfg = load_config()
    k = cfg.get("admin_recovery_key")
    if not k:
        k = "-".join("".join(secrets.choice(_RECOVERY_ALPHABET) for _ in range(4)) for _ in range(4))
        cfg["admin_recovery_key"] = k
        save_config(cfg)
    return k


FORGE_MIRRORS = [BMCL + "/maven/net/minecraftforge/forge",
                 "https://maven.minecraftforge.net/net/minecraftforge/forge"]


def java_sources(major):
    v = int(major)
    return [f"https://api.adoptium.net/v3/binary/latest/{v}/ga/windows/x64/jdk/hotspot/normal/eclipse",
            f"https://corretto.aws/downloads/latest/amazon-corretto-{v}-x64-windows-jdk.zip"]


GRAPHICS_PRESETS = {
    "Минимум": {"renderDistance": "4", "simulationDistance": "4", "graphicsMode": "0", "ao": "false", "vsync": "false", "fpsLimit": "60", "clouds": "false", "particles": "0", "mipmapLevels": "0", "entityShadows": "false"},
    "Низкие": {"renderDistance": "8", "simulationDistance": "6", "graphicsMode": "0", "ao": "false", "vsync": "true", "fpsLimit": "60", "clouds": "false", "particles": "1", "mipmapLevels": "1", "entityShadows": "false"},
    "Средние": {"renderDistance": "12", "simulationDistance": "8", "graphicsMode": "1", "ao": "true", "vsync": "true", "fpsLimit": "60", "clouds": "true", "particles": "2", "mipmapLevels": "4", "entityShadows": "true"},
    "Высокие": {"renderDistance": "20", "simulationDistance": "12", "graphicsMode": "2", "ao": "true", "vsync": "true", "fpsLimit": "120", "clouds": "true", "particles": "2", "mipmapLevels": "4", "entityShadows": "true"},
    "Ультра": {"renderDistance": "32", "simulationDistance": "16", "graphicsMode": "2", "ao": "true", "vsync": "false", "fpsLimit": "unlimited", "clouds": "true", "particles": "2", "mipmapLevels": "4", "entityShadows": "true"},
}

DEFAULT_PROJECTS = [
    {"id": "jazzer", "name": "JAZZER", "full_desc": "Мрачное фэнтези. Магия, руины и то, что живёт под ними.",
     "color": "#2e1065", "color2": "#7c4dff", "accent": "#8b5cf6", "accent_hi": "#a78bfa",
     "icon": "🧙", "tags": ["RPG", "Магия", "Forge"], "bg_pattern": "fantasy",
     "mc_version": "1.20.1", "mod_loader": "forge", "forge_version": "47.4.10"},
    {"id": "ginmin", "name": "GINMIN", "full_desc": "Индустриальный постапокалипсис. Конвейеры, ржавчина, реакторы.",
     "color": "#431407", "color2": "#ff6d3a", "accent": "#f97316", "accent_hi": "#fb923c",
     "icon": "🔧", "tags": ["Техно", "Create", "Forge"], "bg_pattern": "industrial",
     "mc_version": "1.20.1", "mod_loader": "forge", "forge_version": "47.4.10"},
    {"id": "minmo", "name": "MINMO", "full_desc": "Прогресс от камня до космоса. Хардкор без поблажек.",
     "color": "#052e2b", "color2": "#10b981", "accent": "#10b981", "accent_hi": "#34d399",
     "icon": "🌿", "tags": ["Хардкор", "Выживание", "Forge"], "bg_pattern": "nature",
     "mc_version": "1.20.1", "mod_loader": "forge", "forge_version": "47.4.10"},
    {"id": "jazzeranarxi", "name": "JazzerAnarxi", "full_desc": "Чистая анархия. Никаких правил, только ты и мир.",
     "color": "#1a0505", "color2": "#7f1d1d", "accent": "#ef4444", "accent_hi": "#f87171",
     "icon": "💀", "tags": ["Анархия", "Vanilla", "PvP"], "bg_pattern": "anarchy",
     "mc_version": "26.3", "mod_loader": "vanilla"},
]
DEFAULT_SOCIALS = [{"name": "VK", "url": "https://vk.com", "icon": "🔵"},
                   {"name": "Discord", "url": "https://discord.gg", "icon": "💬"}]
DEFAULT_NEWS = [
    {"date": "18 дек 2026", "icon": "📡", "title": f"{LAUNCHER_NAME} v{LAUNCHER_VERSION}",
     "desc": "Канал обновлений, редактор новостей, скрытый вход.", "hot": True},
    {"date": "18 дек 2026", "icon": "💀", "title": "JazzerAnarxi → 26.3",
     "desc": "Новая схема версий Mojang. Требуется Java 25.", "hot": True},
    {"date": "17 дек 2026", "icon": "🛰️", "title": "Каскад зеркал",
     "desc": "Репутация источников и SHA1 каждого файла.", "hot": False},
]

CHEAT_KEYWORDS = ["xray", "cheat", "hack", "wurst", "aristois", "impact", "meteor", "inertia",
                  "future", "rusherhack", "konas", "freecam", "tracers", "esp", "aimbot",
                  "killaura", "autoclicker", "flyhack", "speedhack", "nofall", "scaffold"]
GITHUB_FALLBACKS = {
    "flywheel": "https://github.com/Jozufozu/Flywheel/releases/download/0.6.10/flywheel-forge-1.20.1-0.6.10.jar",
    "kotlinforforge": "https://github.com/thedarkcolour/KotlinForForge/releases/download/4.12.0/kotlinforforge-4.12.0-all.jar",
}


# =========================================================================
#  КАНАЛ: подпись и чтение
# =========================================================================
def sign_payload(payload):
    canon = json.dumps(payload, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hmac.new(UPDATE_KEY, canon.encode("utf-8"), hashlib.sha256).hexdigest()


def verify_envelope(env):
    if not isinstance(env, dict) or "payload" not in env:
        return None
    if not hmac.compare_digest(sign_payload(env["payload"]), str(env.get("sig", ""))):
        return None
    return env["payload"]


def _cached_channel_payload():
    try:
        if P.channel.exists():
            return verify_envelope(json.loads(P.channel.read_text(encoding="utf-8")))
    except Exception:
        pass
    return None


def load_effective():
    proj, soc = DEFAULT_PROJECTS, DEFAULT_SOCIALS
    pl = _cached_channel_payload()
    if pl:
        if isinstance(pl.get("projects"), list) and pl["projects"]:
            proj = pl["projects"]
        if isinstance(pl.get("socials"), list) and pl["socials"]:
            soc = pl["socials"]
    return proj, soc


PROJECTS, SOCIALS = load_effective()


def load_news():
    pl = _cached_channel_payload()
    if pl and isinstance(pl.get("news"), list) and pl["news"]:
        return pl["news"][:8]
    if P.news.exists():
        try:
            d = json.loads(P.news.read_text(encoding="utf-8"))
            if isinstance(d, list) and d:
                return d[:8]
        except Exception:
            pass
    return DEFAULT_NEWS.copy()


def save_news(news):
    try:
        P.news.write_text(json.dumps(news, indent=2, ensure_ascii=False), encoding="utf-8")
        P.news_export.write_text(json.dumps(news, indent=2, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass


def fetch_channel(url, force=False):
    if not url:
        return None, "URL канала не задан"
    if not force and P.channel.exists():
        try:
            if time.time() - P.channel.stat().st_mtime < CHANNEL_TTL:
                pl = verify_envelope(json.loads(P.channel.read_text(encoding="utf-8")))
                if pl:
                    return pl, ""
        except Exception:
            pass
    env, err = None, ""
    try:
        r = http_session.get(url, timeout=(10, 40))
        if r.status_code == 200:
            env = r.json()
        else:
            err = f"HTTP {r.status_code}"
    except Exception as e:
        err = str(e)[:120]
    if env is None:
        pl = _cached_channel_payload()
        if pl:
            return pl, f"из кэша ({err})"
        return None, err or "нет данных"
    pl = verify_envelope(env)
    if pl is None:
        logger.error("Подпись канала не совпала — данные отклонены")
        return None, "подпись не совпала"
    try:
        P.channel.write_text(json.dumps(env, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass
    return pl, ""


def ver_tuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", str(v))[:4]) or (0,)


# =========================================================================
#  ЗАГРУЗЧИК ФАЙЛОВ
# =========================================================================
def _mirror_candidates(url):
    if not url:
        return [url]
    if "resources.download.minecraft.net/" in url:
        t = url.split("resources.download.minecraft.net/", 1)[1]
        return _order([m + t for m in ASSET_MIRRORS])
    for sep in ("libraries.minecraft.net/", "/maven2/"):
        if sep in url:
            t = url.split(sep, 1)[1]
            return _order([m + t for m in LIB_MIRRORS] + [url])
    if "maven.minecraftforge.net/" in url:
        return _order([BMCL + "/maven/" + url.split("maven.minecraftforge.net/", 1)[1], url])
    if "files.minecraftforge.net/maven/" in url:
        return _order([BMCL + "/maven/" + url.split("files.minecraftforge.net/maven/", 1)[1], url])
    return _meta_candidates(url)


def smart_download(url, path, callback=None, sha1=None, lzma_compressed=False,
                   session=None, minecraft_directory=None, overwrite=False):
    import lzma
    callback = callback or {}
    if minecraft_directory is not None:
        try:
            _helper.check_path_inside_minecraft_directory(minecraft_directory, path)
        except Exception:
            pass
    if os.path.isfile(path) and not overwrite:
        if sha1 is None:
            return False
        try:
            if _helper.get_sha1_hash(path) == sha1:
                return False
        except Exception:
            pass
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
    except Exception:
        pass
    try:
        callback.get("setStatus", lambda *_: None)("Загрузка " + os.path.basename(path))
    except Exception:
        pass

    tmp = str(path) + ".part"
    for cand in _mirror_candidates(url):
        r = None
        try:
            r = _dl.get(cand, stream=True, timeout=(8, 60))
            if r.status_code != 200:
                r.close(); _report(cand, None); continue
            if lzma_compressed:
                data = lzma.decompress(r.content)
                r.close()
                if not data or (sha1 and hashlib.sha1(data).hexdigest() != sha1):
                    _report(cand, False); continue
                with open(tmp, "wb") as f:
                    f.write(data)
                size = len(data)
            else:
                dig = hashlib.sha1() if sha1 else None
                size = 0
                with open(tmp, "wb") as f:
                    for chunk in r.iter_content(1 << 16):
                        if chunk:
                            f.write(chunk); size += len(chunk)
                            if dig is not None:
                                dig.update(chunk)
                r.close()
                if size == 0 or (sha1 and dig.hexdigest() != sha1):
                    _report(cand, False); continue
            os.replace(tmp, path)
            _report(cand, True)
            _dl_stats["ok"] += 1
            _dl_stats["bytes"] += size
            return True
        except Exception as e:
            try:
                if r is not None:
                    r.close()
            except Exception:
                pass
            _ban_dns(cand) if _is_dns_error(e) else _report(cand, False)
            try:
                if os.path.exists(tmp):
                    os.remove(tmp)
            except Exception:
                pass
            continue
    _dl_stats["fail"] += 1
    logger.error(f"Не скачан: {os.path.basename(path)} ({url})")
    return False


def _noop_runtime(*a, **k):
    return None


def patch_launcher_lib():
    patched = rt = 0
    for mod in pkgutil.walk_packages(minecraft_launcher_lib.__path__,
                                     minecraft_launcher_lib.__name__ + "."):
        try:
            mm = importlib.import_module(mod.name)
            f = getattr(mm, "download_file", None)
            if f is not None and getattr(f, "__module__", "") == "minecraft_launcher_lib._helper":
                mm.download_file = smart_download
                patched += 1
            if not USE_MOJANG_RUNTIME:
                r = getattr(mm, "install_jvm_runtime", None)
                if r is not None and getattr(r, "__module__", "") == "minecraft_launcher_lib.runtime":
                    mm.install_jvm_runtime = _noop_runtime
                    rt += 1
        except Exception:
            pass
    _helper.download_file = smart_download
    if not USE_MOJANG_RUNTIME:
        try:
            from minecraft_launcher_lib import runtime as _rt
            _rt.install_jvm_runtime = _noop_runtime
        except Exception:
            pass

    for fn, pos in (("install_libraries", 4), ("install_assets", 3)):
        orig = getattr(_mll_install, fn, None)
        if orig is None:
            continue

        def make(o, idx):
            def wrapper(*a, **k):
                if len(a) > idx:
                    a = a[:idx] + (DOWNLOAD_WORKERS,) + a[idx + 1:]
                else:
                    k["max_workers"] = DOWNLOAD_WORKERS
                return o(*a, **k)
            return wrapper
        setattr(_mll_install, fn, make(orig, pos))

    logger.info(f"🔧 Загрузчик в {patched} модулях, потоков {DOWNLOAD_WORKERS}, runtime отключён ({rt})")


patch_launcher_lib()


# =========================================================================
#  МАНИФЕСТ MINECRAFT / ВЕРСИИ
# =========================================================================
_manifest_mem = {"data": None, "ts": 0.0}
_vjson_mem = {}
_resolve_lock = threading.Lock()


def parse_version(v):
    nums = [int(x) for x in re.findall(r"\d+", str(v))]
    if not nums:
        return (0, (0, 0, 0))
    if nums[0] == 1:
        while len(nums) < 3:
            nums.append(0)
        return (0, tuple(nums[:3]))
    while len(nums) < 2:
        nums.append(0)
    return (1, tuple(nums[:2]))


def version_key(v):
    s, t = parse_version(v)
    return (s,) + t


def java_guess(v):
    s, t = parse_version(v)
    if s == 1 or t >= (1, 20, 5):
        return 21
    if t >= (1, 17, 0):
        return 17
    return 8


def get_manifest(force=False):
    with _resolve_lock:
        now = time.time()
        if not force and _manifest_mem["data"] and now - _manifest_mem["ts"] < MANIFEST_TTL:
            return _manifest_mem["data"]
        if not force and P.manifest.exists():
            try:
                if now - P.manifest.stat().st_mtime < MANIFEST_TTL:
                    d = json.loads(P.manifest.read_text(encoding="utf-8"))
                    _manifest_mem.update({"data": d, "ts": now})
                    return d
            except Exception:
                pass
        last = None
        for url in _order([MANIFEST_URL, BMCL + "/mc/game/version_manifest_v2.json"]):
            try:
                r = http_session.get(url, timeout=(8, 40))
                if r.status_code == 200:
                    d = r.json()
                    if d.get("versions"):
                        P.manifest.write_text(json.dumps(d), encoding="utf-8")
                        _manifest_mem.update({"data": d, "ts": now})
                        return d
            except Exception as e:
                last = e
        if P.manifest.exists():
            try:
                d = json.loads(P.manifest.read_text(encoding="utf-8"))
                _manifest_mem.update({"data": d, "ts": now})
                logger.warning(f"Манифест из кэша: {last}")
                return d
            except Exception:
                pass
        logger.error(f"Манифест недоступен: {last}")
        return None


def resolve_version(requested, force=False):
    man = get_manifest(force=force)
    if not man:
        return requested, "манифест недоступен"
    ids = {v["id"]: v for v in man.get("versions", [])}
    if requested in ids:
        return requested, ""
    same = [i for i in ids if i.startswith(str(requested).split(".")[0] + ".")]
    if same:
        same.sort(key=version_key, reverse=True)
        return same[0], f"{requested} нет, взята {same[0]}"
    rel = [v["id"] for v in man["versions"] if v.get("type") == "release"]
    latest = man.get("latest", {}).get("release") or (rel[0] if rel else requested)
    return latest, f"{requested} нет, взята {latest}"


def get_version_json(vid, force=False, allow_network=True):
    if not force and vid in _vjson_mem:
        return _vjson_mem[vid]
    for p in (P.cache / f"version_{vid}.json", P.game / "versions" / vid / f"{vid}.json"):
        if not force and p.exists():
            try:
                d = json.loads(p.read_text(encoding="utf-8"))
                _vjson_mem[vid] = d
                return d
            except Exception:
                pass
    if not allow_network:
        return None
    man = get_manifest(force=force)
    url = None
    if man:
        for v in man.get("versions", []):
            if v["id"] == vid:
                url = v.get("url"); break
    if url:
        for u in _meta_candidates(url):
            try:
                r = http_session.get(u, timeout=(8, 40))
                if r.status_code == 200:
                    d = r.json()
                    (P.cache / f"version_{vid}.json").write_text(json.dumps(d), encoding="utf-8")
                    _vjson_mem[vid] = d
                    return d
            except Exception:
                continue
    return None


def required_java_for(v, force=False, allow_network=True):
    d = get_version_json(v, force=force, allow_network=allow_network)
    if d:
        try:
            m = int(d["javaVersion"]["majorVersion"])
            if m > 0:
                return m
        except Exception:
            pass
    return java_guess(v)


# =========================================================================
#  JAVA
# =========================================================================
_java_lock = threading.Lock()
_java_busy = set()
_jver_cache = {}


def get_java_version(p):
    key = None
    try:
        st = os.stat(p)
        key = (str(p), int(st.st_mtime), st.st_size)
        if key in _jver_cache:
            return _jver_cache[key]
    except Exception:
        key = None
    v = 0
    try:
        r = subprocess.run([p, "-version"], capture_output=True, text=True,
                           timeout=25, creationflags=NO_WINDOW_FLAG)
        m = re.search(r'version "(\d+)(?:\.(\d+))?', (r.stderr + r.stdout).lower())
        if m:
            maj = int(m.group(1))
            v = int(m.group(2)) if maj == 1 and m.group(2) else maj
    except Exception:
        v = 0
    if key:
        _jver_cache[key] = v
    return v


def is_java_executable(p):
    try:
        r = subprocess.run([p, "-version"], capture_output=True, text=True,
                           timeout=25, creationflags=NO_WINDOW_FLAG)
        return r.returncode == 0 or "java" in (r.stderr + r.stdout).lower()
    except Exception:
        return False


def find_java(min_version=17):
    cfg = load_config()
    jp = cfg.get("java_paths") or {}
    ordered = [jp.get(str(min_version))]
    ordered += [jp[k] for k in sorted(jp, key=lambda x: int(x) if str(x).isdigit() else 0, reverse=True)]
    ordered.append(cfg.get("java_path"))
    for cand in ordered:
        if cand and Path(cand).exists() and get_java_version(cand) >= min_version:
            return cand
    if P.java.exists():
        found = []
        for e in P.java.rglob("java.exe" if platform.system() == "Windows" else "java"):
            if e.is_file():
                v = get_java_version(str(e))
                if v >= min_version:
                    found.append((v, str(e)))
        if found:
            found.sort()
            return found[0][1]
    if platform.system() == "Windows":
        pf = os.getenv("PROGRAMFILES", "C:\\Program Files")
        for var in ["PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA", "APPDATA"]:
            b = os.getenv(var)
            if not b:
                continue
            b = Path(b) / "Java"
            if not b.exists():
                continue
            try:
                entries = list(b.iterdir())
            except OSError:
                continue
            for d in entries:
                for n in ("java.exe", "javaw.exe"):
                    e = d / "bin" / n
                    if e.exists() and get_java_version(str(e)) >= min_version:
                        return str(e)
        for root in [Path(pf) / "Eclipse Adoptium", Path(pf) / "Amazon Corretto",
                     Path(pf) / "Zulu", Path(pf) / "Microsoft"]:
            if root.exists():
                for e in root.rglob("java.exe"):
                    if get_java_version(str(e)) >= min_version:
                        return str(e)
    return None


def install_java(version=17, cb=None):
    def say(m, l="warning"):
        if cb:
            try:
                cb(m, l)
            except TypeError:
                cb(m)
    if platform.system() != "Windows":
        say("❌ Автоустановка Java только для Windows.", "error")
        return None
    version = int(version)
    if version in _java_busy:
        say(f"⏳ Java {version} уже ставится...", "warning")
        return None
    with _java_lock:
        _java_busy.add(version)
    try:
        target = P.java / f"jdk{version}"
        if target.exists():
            for e in target.rglob("java.exe"):
                if get_java_version(str(e)) >= version:
                    cfg = load_config()
                    cfg.setdefault("java_paths", {})[str(version)] = str(e)
                    cfg["java_path"] = str(e); save_config(cfg)
                    say(f"✅ Java {version} уже есть.", "success")
                    return str(e)
        ex = find_java(version)
        if ex:
            cfg = load_config()
            cfg.setdefault("java_paths", {})[str(version)] = ex
            save_config(cfg)
            say(f"✅ Найдена Java {get_java_version(ex)}", "success")
            return ex
        say(f"📥 Загрузка Java {version}...", "warning")
        logger.info(f"Качаю Java {version} в {target}")
        if target.exists():
            shutil.rmtree(target, ignore_errors=True)
        target.mkdir(parents=True, exist_ok=True)
        zp = target / f"jdk{version}.zip"
        for url in java_sources(version):
            try:
                r = http_session.get(url, stream=True, timeout=(15, 180))
                if r.status_code != 200:
                    r.close(); continue
                total = int(r.headers.get("content-length", 0)); done = 0
                with open(zp, "wb") as f:
                    for ch in r.iter_content(1 << 16):
                        if ch:
                            f.write(ch); done += len(ch)
                            say(f"📥 Java {version}... "
                                + (f"{int(100 * done / total)}%" if total else f"{done / 1048576:.0f} МБ"),
                                "warning")
                r.close()
                if not zp.exists() or zp.stat().st_size < 40_000_000:
                    continue
                say(f"📦 Распаковка Java {version}...", "warning")
                with zipfile.ZipFile(zp) as zf:
                    zf.extractall(target)
                try:
                    zp.unlink()
                except Exception:
                    pass
                time.sleep(2.5)
                for e in target.rglob("java.exe"):
                    if get_java_version(str(e)) >= version:
                        cfg = load_config()
                        cfg.setdefault("java_paths", {})[str(version)] = str(e)
                        cfg["java_path"] = str(e); save_config(cfg)
                        logger.info(f"Java {version}: {e}")
                        say(f"✅ Java {version} установлена!", "success")
                        return str(e)
            except Exception as e:
                logger.warning(f"Java {version} с {url}: {e}")
                continue
        say(f"❌ Java {version} не скачалась. Укажите путь (📁).", "error")
        return None
    finally:
        with _java_lock:
            _java_busy.discard(version)


# =========================================================================
#  ГРАФИКА / FORGE
# =========================================================================
def apply_graphics_preset(name):
    if name not in GRAPHICS_PRESETS:
        return
    s = GRAPHICS_PRESETS[name]
    op = P.game / "options.txt"
    km = {"renderDistance": "renderDistance", "simulationDistance": "simulationDistance",
          "graphicsMode": "graphicsMode", "ao": "ao", "vsync": "enableVsync", "fpsLimit": "maxFps",
          "clouds": "enableClouds", "particles": "particles", "mipmapLevels": "mipmapLevels",
          "entityShadows": "entityShadows"}
    ex = {}
    if op.exists():
        try:
            for line in op.read_text(encoding="utf-8").splitlines():
                if ":" in line:
                    k, v = line.split(":", 1)
                    ex[k.strip()] = v.strip()
        except Exception:
            pass
    for our, mc in km.items():
        if our in s:
            v = str(s[our])
            ex[mc] = "260" if v.lower() == "unlimited" else v.lower()
    for k, v in {"guiScale": "0", "lang": "ru_ru"}.items():
        ex.setdefault(k, v)
    op.parent.mkdir(parents=True, exist_ok=True)
    op.write_text("".join(f"{k}:{v}\n" for k, v in ex.items()), encoding="utf-8")


def install_forge(mc, fv, java, cb=None):
    def say(m):
        if cb: cb(m)
    name = f"forge-{mc}-{fv}-installer.jar"
    ip = P.data / name
    for n in (f"{mc}-forge-{fv}", f"forge-{mc}-{fv}"):
        d = P.game / "versions" / n
        if d.exists() and (d / f"{n}.json").exists():
            say("✅ Forge уже установлен")
            return True
    pf = P.game / "launcher_profiles.json"
    if not pf.exists():
        pf.parent.mkdir(parents=True, exist_ok=True)
        pf.write_text(json.dumps({"profiles": {"forge": {
            "name": "forge", "lastVersionId": f"{mc}-forge-{fv}", "type": "custom"}},
            "selectedProfile": "forge", "clientToken": uuid.uuid4().hex}, indent=2))
    if not ip.exists() or ip.stat().st_size < 100000:
        say("📥 Скачивание Forge...")
        for mirror in FORGE_MIRRORS:
            try:
                r = http_session.get(f"{mirror}/{mc}-{fv}/{name}", stream=True, timeout=(10, 120))
                if r.status_code == 200:
                    with open(ip, "wb") as f:
                        shutil.copyfileobj(r.raw, f)
                r.close()
                if ip.exists() and ip.stat().st_size > 100000:
                    break
            except Exception:
                continue
    if not ip.exists() or ip.stat().st_size < 100000:
        say("❌ Установщик Forge не скачан")
        return False
    say("⚙️ Установка Forge...")
    try:
        p = subprocess.Popen([java, "-jar", str(ip), "--installClient", str(P.game)],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             creationflags=NO_WINDOW_FLAG, cwd=str(P.game))
        for line in p.stdout:
            logger.info(f"Forge: {line.strip()}")
        p.wait(timeout=1200)
        return p.returncode == 0
    except Exception as e:
        logger.error(f"Forge: {e}")
        return False


# =========================================================================
#  МОДЫ
# =========================================================================
XOR_CHUNK_SIZE = 4 * 1024 * 1024


def _xor(data, offset=0):
    if not data:
        return b""
    k = ENCRYPTION_KEY; kl = len(k); sh = offset % kl
    tiled = (k * ((len(data) // kl) + 2))[sh:sh + len(data)]
    return (int.from_bytes(data, "little") ^ int.from_bytes(tiled, "little")).to_bytes(len(data), "little")


def encrypt_mod(src, out):
    n = src.name.encode("utf-8")
    with open(src, "rb") as fi, open(out, "wb") as fo:
        fo.write(len(n).to_bytes(4, "big") + n)
        off = 0
        while True:
            c = fi.read(XOR_CHUNK_SIZE)
            if not c:
                break
            fo.write(_xor(c, off)); off += len(c)


def decrypt_mod(vf, out):
    name = get_vault_mod_name(vf)
    if name is None:
        raise ValueError(f"Битый заголовок {vf}")
    with open(vf, "rb") as fi, open(out, "wb") as fo:
        fi.seek(4 + len(name.encode("utf-8")))
        off = 0
        while True:
            c = fi.read(XOR_CHUNK_SIZE)
            if not c:
                break
            fo.write(_xor(c, off)); off += len(c)
    return name


def get_vault_mod_name(vf):
    try:
        with open(vf, "rb") as f:
            n = int.from_bytes(f.read(4), "big")
            return f.read(n).decode("utf-8")
    except Exception:
        return None


def get_file_md5(fp):
    h = hashlib.md5()
    with open(fp, "rb") as f:
        for c in iter(lambda: f.read(XOR_CHUNK_SIZE), b""):
            h.update(c)
    return h.hexdigest()


def get_file_hmac_sha256(fp):
    m = hmac.new(WHITELIST_HASH_KEY, digestmod=hashlib.sha256)
    with open(fp, "rb") as f:
        for c in iter(lambda: f.read(XOR_CHUNK_SIZE), b""):
            m.update(c)
    return m.hexdigest()


def prepare_mods(cb=None):
    if P.mods_hidden.exists():
        if cb: cb("📦 Восстановление модов...", "warning")
        shutil.rmtree(P.mods, ignore_errors=True)
        try:
            P.mods_hidden.rename(P.mods)
        except Exception as e:
            logger.error(f"Восстановление: {e}")
    if not P.vault.exists():
        return True
    P.mods.mkdir(parents=True, exist_ok=True)
    files = sorted(P.vault.glob("*.enc"))
    if not files:
        return True
    extracted = errors = 0
    for i, vf in enumerate(files):
        name = get_vault_mod_name(vf)
        if not name:
            continue
        final = P.mods / name
        exp = vf.stat().st_size - 4 - len(name.encode("utf-8"))
        if final.exists() and final.stat().st_size == exp:
            continue
        if cb and i % 5 == 0:
            cb(f"📦 Расшифровка {i}/{len(files)}...", "warning")
        try:
            tmp = P.mods / f"_temp_{i}.jar"
            decrypt_mod(vf, tmp)
            if final.exists():
                final.unlink()
            tmp.rename(final); extracted += 1
        except Exception as e:
            logger.error(f"{vf.name}: {e}"); errors += 1
    if cb and extracted:
        cb(f"✅ Расшифровано: {extracted}", "success")
    return errors == 0


def hide_mods():
    if P.mods.exists():
        shutil.rmtree(P.mods_hidden, ignore_errors=True)
        try:
            P.mods.rename(P.mods_hidden)
        except Exception:
            pass


def purge_mods():
    shutil.rmtree(P.mods, ignore_errors=True)
    shutil.rmtree(P.mods_hidden, ignore_errors=True)


def save_mods_whitelist(d):
    P.whitelist.write_text(json.dumps(d, indent=2, ensure_ascii=False))


def load_mods_whitelist():
    if P.whitelist.exists():
        try:
            return json.loads(P.whitelist.read_text(encoding="utf-8"))
        except Exception:
            pass
    return {}


def check_mods_integrity(cb=None):
    if not P.mods.exists():
        return True, None
    wl = load_mods_whitelist()
    inst = list(P.mods.glob("*.jar"))
    if not wl and inst:
        return False, [{"message": f"* хмм, {m.name[:40]}... откуда он?"} for m in inst]
    if not wl:
        return True, None
    viol = []; up = False
    for i, mp in enumerate(inst):
        if cb and i % 10 == 0:
            cb(f"💀 Проверка модов {i}/{len(inst)}...", "warning")
        for kw in CHEAT_KEYWORDS:
            if re.search(r"(?:^|[^a-z0-9])" + re.escape(kw) + r"(?:$|[^a-z0-9])", mp.name.lower()):
                viol.append({"message": f"* {kw}? серьёзно?"}); break
        if mp.name not in wl:
            viol.append({"message": f"* {mp.name[:40]} — не припомню такого."})
        else:
            try:
                st = wl[mp.name]
                if st == get_file_md5(mp):
                    wl[mp.name] = get_file_hmac_sha256(mp); up = True
                elif st != get_file_hmac_sha256(mp):
                    viol.append({"message": f"* {mp.name[:40]} подозрительный."})
            except Exception as e:
                viol.append({"message": f"* ошибка чтения: {e}"})
    if up:
        save_mods_whitelist(wl)
    return (False, viol) if viol else (True, None)


def generate_whitelist_from_vault(cb=None):
    if not P.vault.exists():
        return {}
    wl = {}
    td = P.game / "_temp_check"
    td.mkdir(parents=True, exist_ok=True)
    for vf in sorted(P.vault.glob("*.enc")):
        try:
            tp = td / f"_{vf.stem}.jar"
            n = decrypt_mod(vf, tp)
            wl[n] = get_file_hmac_sha256(tp); tp.unlink()
        except Exception:
            pass
    shutil.rmtree(td, ignore_errors=True)
    save_mods_whitelist(wl)
    if cb: cb(f"📋 Whitelist: {len(wl)}", "success")
    return wl


def _save_mod_bytes(content, name):
    try:
        td = P.data / "_temp_deps"; td.mkdir(parents=True, exist_ok=True)
        tj = td / name; tj.write_bytes(content)
        idx = max([int(f.stem.split("_")[1]) for f in P.vault.glob("mod_*.enc")
                   if f.stem.split("_")[1].isdigit()] + [0]) + 1
        encrypt_mod(tj, P.vault / f"mod_{idx:04d}.enc")
        shutil.copy2(tj, P.archive / name); tj.unlink()
        return True
    except Exception as e:
        logger.error(f"Сохранение мода: {e}")
        return False


def download_dependency_cascade(mod_id, mc="1.20.1", cb=None):
    for base in ["https://mod.mcimirror.top/modrinth/v2", "https://api.modrinth.com/v2"]:
        try:
            r = http_session.get(f"{base}/project/{mod_id}/version",
                                 params={"loaders": '["forge"]', "game_versions": f'["{mc}"]'},
                                 timeout=(8, 20))
            if r.status_code == 200 and r.json():
                vs = r.json()
                v = next((x for x in vs if x.get("version_type") == "release"), vs[0])
                fs = v.get("files", [])
                if fs:
                    fu, fn = fs[0].get("url"), fs[0].get("filename")
                    if fu and "cdn.modrinth.com" in fu:
                        fu = fu.replace("cdn.modrinth.com", "mod.mcimirror.top")
                    resp = http_session.get(fu, timeout=(8, 60))
                    if resp.status_code == 200 and len(resp.content) > 10000:
                        return _save_mod_bytes(resp.content, fn)
        except Exception:
            pass
    if mod_id in GITHUB_FALLBACKS:
        try:
            r = http_session.get(GITHUB_FALLBACKS[mod_id], timeout=(8, 60))
            if r.status_code == 200 and len(r.content) > 5000:
                return _save_mod_bytes(r.content, GITHUB_FALLBACKS[mod_id].split("/")[-1])
        except Exception:
            pass
    logger.error(f"Не найден мод '{mod_id}'")
    return False


def sync_mods(mod_list, cb=None):
    added = errors = 0
    tmpd = P.data / "_sync_mods"; tmpd.mkdir(parents=True, exist_ok=True)
    known = {get_vault_mod_name(v) for v in P.vault.glob("*.enc")}
    known.discard(None)
    for m in mod_list or []:
        name, url, sha1 = m.get("name"), m.get("url"), m.get("sha1")
        if not name or not url or name in known:
            continue
        if cb: cb(f"📦 Мод {name}...", "warning")
        tp = tmpd / name
        if smart_download(url, str(tp), sha1=sha1):
            try:
                idx = max([int(f.stem.split("_")[1]) for f in P.vault.glob("mod_*.enc")
                           if f.stem.split("_")[1].isdigit()] + [0]) + 1
                encrypt_mod(tp, P.vault / f"mod_{idx:04d}.enc")
                shutil.copy2(tp, P.archive / name)
                try:
                    tp.unlink()
                except Exception:
                    pass
                added += 1
            except Exception as e:
                logger.error(f"Мод {name}: {e}"); errors += 1
        else:
            errors += 1
    shutil.rmtree(tmpd, ignore_errors=True)
    if added:
        generate_whitelist_from_vault()
    return added, errors


# =========================================================================
#  УСТАНОВКА ИГРЫ
# =========================================================================
def manual_install(vid, data, cb=None, progress_cb=None):
    def say(m, l="warning"):
        if cb: cb(m, l)
    st = {"max": 1, "cur": 0}

    def _max(v):
        try: st["max"] = max(1, int(v))
        except Exception: pass

    def _prog(v):
        try: st["cur"] = max(0, int(v))
        except Exception: pass
        if progress_cb: progress_cb(st["cur"], st["max"])
    callback = {"setStatus": lambda t: say(t), "setProgress": _prog, "setMax": _max}
    vd = P.game / "versions" / vid
    vd.mkdir(parents=True, exist_ok=True)
    (vd / f"{vid}.json").write_text(json.dumps(data), encoding="utf-8")
    say(f"📚 Библиотеки {vid}...", "warning")
    _mll_install.install_libraries(vid, data.get("libraries", []), str(P.game), callback)
    if "assetIndex" in data:
        say(f"🎨 Ассеты {vid}...", "warning")
        _mll_install.install_assets(data, str(P.game), callback)
    ok = False
    try:
        c = data["downloads"]["client"]
        ok = smart_download(c["url"], str(vd / f"{vid}.jar"), callback=callback,
                            sha1=c.get("sha1"), minecraft_directory=str(P.game))
    except Exception as e:
        logger.error(f"client.jar: {e}")
    if not ok:
        ok = (vd / f"{vid}.jar").exists()
    try:
        lg = data["logging"]["client"]["file"]
        smart_download(lg["url"], str(P.game / "assets" / "log_configs" / lg["id"]),
                       callback=callback, sha1=lg.get("sha1"), minecraft_directory=str(P.game))
    except Exception:
        pass
    try:
        from minecraft_launcher_lib.natives import get_natives, extract_natives_file
        for lib in data.get("libraries", []):
            nat = get_natives(lib)
            if nat:
                j = P.game / "libraries" / lib["downloads"]["classifiers"][nat]["path"]
                if j.exists():
                    extract_natives_file(str(j), str(vd / "natives"))
    except Exception:
        pass
    return ok


def install_game(project, cb=None, progress_cb=None):
    def say(m, l="warning"):
        if cb: cb(m, l)
    req = project.get("mc_version", "1.20.1")
    loader = project.get("mod_loader", "forge")
    fv = project.get("forge_version", "47.4.10")
    try:
        free = disk_free(P.game)
        if 0 <= free < SPACE_FOR_INSTALL:
            say(f"❌ Мало места: {P.game} — {fmt_gb(free)}, нужно {fmt_gb(SPACE_FOR_INSTALL)}", "error")
            return False
        vid, note = resolve_version(req)
        if note:
            logger.warning(note); say(f"⚠️ {note}", "warning")
        cfg = load_config(); cfg.setdefault("resolved_versions", {})[project["id"]] = vid
        save_config(cfg)
        rj = required_java_for(vid)
        logger.info(f"{vid}: Java {rj}, {P.game}")
        say(f"📥 Minecraft {vid} · Java {rj} · {loader.upper()}", "warning")
        if not USE_MOJANG_RUNTIME:
            shutil.rmtree(P.game / "runtime", ignore_errors=True)
        st = {"max": 1, "cur": 0}

        def _max(v):
            try: st["max"] = max(1, int(v))
            except Exception: pass

        def _prog(v):
            try: st["cur"] = max(0, int(v))
            except Exception: pass
            if progress_cb: progress_cb(st["cur"], st["max"])
        callback = {"setStatus": lambda t: say(t), "setProgress": _prog, "setMax": _max}
        _dl_stats.update({"ok": 0, "fail": 0, "bytes": 0})
        ok = False
        try:
            minecraft_launcher_lib.install.install_minecraft_version(vid, str(P.game), callback=callback)
            ok = (P.game / "versions" / vid / f"{vid}.jar").exists()
        except Exception as e:
            logger.warning(f"Штатный установщик: {e} — ручной режим")
        if not ok:
            d = get_version_json(vid) or get_version_json(vid, force=True)
            if d:
                ok = manual_install(vid, d, cb, progress_cb)
            else:
                say(f"❌ JSON {vid} недоступен", "error")
        logger.info(f"📊 {_dl_stats['ok']} файлов, {_dl_stats['fail']} ошибок, "
                    f"{_dl_stats['bytes'] / 1048576:.1f} МБ")
        logger.info("🏆 " + ", ".join(f"{h}={s[0]}" for h, s in
                                      sorted(_mstats.items(), key=lambda x: -x[1][0])))
        if not ok:
            say("❌ Установка не завершена", "error")
            return False
        if loader == "forge":
            if progress_cb: progress_cb(-1, 1)
            java = find_java(rj)
            if not java:
                java = install_java(rj, cb)
                if not java:
                    return False
            if not install_forge(vid, fv, java, lambda m: say(m)):
                return False
            prepare_mods(cb); generate_whitelist_from_vault(cb); hide_mods()
        else:
            purge_mods()
        if _dl_stats["fail"]:
            say(f"⚠️ {vid} готова, {_dl_stats['fail']} файлов не скачались — повторите", "warning")
        else:
            logger.info(f"✅ {vid} установлена полностью")
            say(f"✅ {vid} установлена!", "success")
        return True
    except Exception as e:
        logger.error(f"Установка: {e}", exc_info=True)
        say(f"❌ {str(e)[:120]}", "error")
        return False


def resolved_version_for(p):
    return (load_config().get("resolved_versions") or {}).get(p["id"]) or p.get("mc_version", "1.20.1")


def find_game_version(p):
    vd = P.game / "versions"
    if not vd.exists():
        return None
    vid = resolved_version_for(p)
    if p.get("mod_loader", "forge") == "vanilla":
        for c in (vid, p.get("mc_version")):
            d = vd / c
            if (d / f"{c}.json").exists() and (d / f"{c}.jar").exists():
                return c
        return None
    for d in vd.iterdir():
        if d.is_dir() and "forge" in d.name.lower() and vid in d.name.lower() and list(d.glob("*.json")):
            return d.name
    return None


def get_minecraft_command(p, username="Player", ram="4", java_path=None):
    vid = find_game_version(p)
    if not vid:
        return None
    try:
        r = max(1, int(ram))
    except Exception:
        r = 4
    o = {"username": username,
         "uuid": uuid.uuid3(uuid.NAMESPACE_OID, "OfflinePlayer:" + username).hex,
         "token": "0", "jvmArguments": [f"-Xmx{r}G", f"-Xms{max(1, r // 2)}G"]}
    if java_path:
        o["executablePath"] = java_path
    try:
        return minecraft_launcher_lib.command.get_minecraft_command(vid, str(P.game), o)
    except Exception as e:
        logger.error(f"Команда запуска: {e}")
        return None


# =========================================================================
#  САМООБНОВЛЕНИЕ
# =========================================================================
def download_update(info, cb=None, progress=None):
    def say(m, l="warning"):
        if cb:
            try:
                cb(m, l)
            except TypeError:
                cb(m)
    url, want = info.get("url"), str(info.get("sha256", "")).lower()
    ver = info.get("version", "?")
    if not url or len(want) != 64:
        say("❌ В манифесте нет url/sha256", "error")
        return None
    suffix = Path(url.split("?")[0]).suffix
    if suffix not in (".py", ".exe"):
        suffix = ".exe" if getattr(sys, "frozen", False) else ".py"
    dest = P.updates / f"JLauncher-{ver}{suffix}"
    dest.parent.mkdir(parents=True, exist_ok=True)
    say(f"📥 Обновление {ver}...", "warning")
    tmp = str(dest) + ".part"
    try:
        r = http_session.get(url, stream=True, timeout=(15, 180))
        if r.status_code != 200:
            say(f"❌ Обновление: HTTP {r.status_code}", "error")
            return None
        total = int(r.headers.get("content-length", 0)); done = 0
        dig = hashlib.sha256()
        with open(tmp, "wb") as f:
            for chunk in r.iter_content(1 << 16):
                if chunk:
                    f.write(chunk); dig.update(chunk); done += len(chunk)
                    if progress and total:
                        progress(done, total)
                    if total:
                        say(f"📥 Обновление {ver}... {int(100 * done / total)}%", "warning")
        r.close()
        if dig.hexdigest() != want:
            os.remove(tmp)
            logger.error("SHA256 обновления не совпал")
            say("❌ Файл обновления повреждён", "error")
            return None
        os.replace(tmp, dest)
        return dest
    except Exception as e:
        say(f"❌ Обновление не скачалось: {str(e)[:100]}", "error")
        return None


def apply_update_and_restart(new_file):
    new_file = Path(new_file)
    if getattr(sys, "frozen", False):
        cur = Path(sys.executable)
        bak = cur.with_suffix(cur.suffix + ".bak")
        try:
            if bak.exists():
                bak.unlink()
            cur.rename(bak)
            shutil.copy2(new_file, cur)
        except Exception as e:
            logger.error(f"Подмена exe: {e}")
            if bak.exists() and not cur.exists():
                bak.rename(cur)
            return None
        return [str(cur)]
    cur = Path(__file__).resolve()
    bak = cur.with_suffix(cur.suffix + ".bak")
    try:
        shutil.copy2(cur, bak)
        shutil.copy2(new_file, cur)
    except Exception as e:
        logger.error(f"Подмена скрипта: {e}")
        return None
    return [sys.executable, str(cur)]


def rollback_update():
    if getattr(sys, "frozen", False):
        cur = Path(sys.executable)
        bak = cur.with_suffix(cur.suffix + ".bak")
        if not bak.exists():
            return False, "Бэкап не найден"
        try:
            tmp = cur.with_suffix(".tmp")
            cur.rename(tmp); bak.rename(cur)
            try:
                tmp.unlink()
            except Exception:
                pass
            return True, "Откат выполнен, перезапустите лаунчер"
        except Exception as e:
            return False, str(e)
    cur = Path(__file__).resolve()
    bak = cur.with_suffix(cur.suffix + ".bak")
    if not bak.exists():
        return False, "Бэкап не найден"
    try:
        shutil.copy2(bak, cur)
        return True, "Откат выполнен, перезапустите лаунчер"
    except Exception as e:
        return False, str(e)


def cleanup_old_binary():
    if getattr(sys, "frozen", False):
        p = Path(sys.executable).with_suffix(Path(sys.executable).suffix + ".tmp")
        if p.exists():
            try:
                p.unlink()
            except Exception:
                pass


cleanup_old_binary()


# =========================================================================
#  GUI
# =========================================================================
class JLauncher(ctk.CTk):
    def __init__(self, open_admin=False):
        super().__init__()
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")
        self.title(f"{LAUNCHER_NAME} v{LAUNCHER_VERSION}")
        self.geometry("1300x900")
        self.minsize(1060, 700)
        self.colors = {"bg": "#08080b", "panel": "#101015", "card": "#191921",
                       "card_hi": "#22222c", "border": "#2a2a35", "text": "#f6f7fb",
                       "dim": "#8b90a3", "dim2": "#5f6478", "ok": "#22c55e",
                       "warn": "#f59e0b", "err": "#ef4444"}
        self.accent = "#ef4444"
        self.accent_hi = "#f87171"
        self.configure(fg_color=self.colors["bg"])
        self.font_logo = ctk.CTkFont(family="Segoe UI", size=25, weight="bold")
        self.font_h = ctk.CTkFont(family="Segoe UI", size=15, weight="bold")
        self.font_b = ctk.CTkFont(family="Segoe UI", size=13, weight="bold")
        self.font_t = ctk.CTkFont(family="Segoe UI", size=12)
        self.font_s = ctk.CTkFont(family="Segoe UI", size=11)
        self.font_play = ctk.CTkFont(family="Segoe UI", size=21, weight="bold")

        cfg = load_config()
        self.current_project = None
        self.is_launching = False
        self._java_autofix_done = False
        self._accent_widgets = []
        self._admin_clicks = []
        self.is_admin = False
        self.update_info = None
        self.news_list = load_news()
        self.nickname_var = ctk.StringVar(value=cfg.get("nickname", "Player"))
        try:
            rv = int(cfg.get("ram", "4"))
        except Exception:
            rv = 4
        self.ram_var = ctk.IntVar(value=max(2, min(16, rv)))
        self.java_var = ctk.StringVar(value=cfg.get("java_path", "") or (find_java(17) or ""))
        self.java_info_var = ctk.StringVar(value="")
        self.quality_var = ctk.StringVar(value=cfg.get("graphics_preset", "Средние"))
        self.ver_info_var = ctk.StringVar(value="—")
        self.work_var = ctk.StringVar(value=str(P.work))
        self.space_var = ctk.StringVar(value="")
        self.upd_var = ctk.StringVar(value="")
        P.ensure()
        self.rpc = None
        try:
            self.rpc = Presence(DISCORD_CLIENT_ID)
            self.rpc.connect()
        except Exception:
            pass
        self._build()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self._select_project(PROJECTS[0])
        self._refresh_space()
        logger.info(f"Рабочая папка {P.work} | игра {P.game} | свободно {fmt_gb(disk_free(P.game))}")
        threading.Thread(target=self._startup_sync, daemon=True).start()
        if open_admin:
            self.is_admin = True
            self.after(700, self._open_admin_panel)

    # ---------- канал ----------
    def _startup_sync(self):
        get_manifest()
        url = load_config().get("channel_url", "")
        if url:
            pl, err = fetch_channel(url)
            if pl:
                self.after(0, lambda: self._apply_channel(pl))
            else:
                logger.warning(f"Канал: {err}")
                self.after(0, lambda: self._set_status(f"Канал недоступен: {err}", "warning"))
        if self.current_project:
            self.after(0, lambda: self._refresh_version_info(self.current_project))

    def _apply_channel(self, pl):
        global PROJECTS, SOCIALS
        if isinstance(pl.get("news"), list) and pl["news"]:
            self.news_list = pl["news"][:8]
            save_news(self.news_list)
            self._rebuild_news()
        if isinstance(pl.get("socials"), list) and pl["socials"]:
            SOCIALS = pl["socials"]
            for btn, soc in zip(self.social_buttons, SOCIALS):
                try:
                    btn.configure(text=f"{soc.get('icon','')} {soc.get('name','')}",
                                  command=lambda u=soc.get("url", ""): webbrowser.open(u))
                except Exception:
                    pass
        if isinstance(pl.get("projects"), list) and pl["projects"]:
            PROJECTS = pl["projects"]
            self._set_status("Сборки обновлены — применятся после перезапуска", "info")
        li = pl.get("launcher") or {}
        if li.get("version") and ver_tuple(li["version"]) > ver_tuple(LAUNCHER_VERSION):
            self.update_info = li
            self.upd_var.set(f"⬆ Доступна v{li['version']}")
            try:
                self.upd_btn.configure(state="normal", fg_color=self.colors["ok"],
                                       hover_color="#16a34a", text_color="#06210f")
            except Exception:
                pass
            if load_config().get("auto_update", True):
                self._do_update()
        mods = pl.get("mods")
        if isinstance(mods, list) and mods and not self.is_launching:
            def work():
                a, e = sync_mods(mods, self._set_status)
                if a:
                    self._set_status(f"📦 Из канала: {a} модов" + (f", {e} ошибок" if e else ""),
                                     "success" if not e else "warning")
            threading.Thread(target=work, daemon=True).start()

    def _do_update(self):
        if self.is_launching:
            self._set_status("Обновление отложено: идёт установка/игра", "warning")
            return
        info = self.update_info
        if not info:
            self._set_status("Обновлений нет", "info")
            return
        self._set_play_button_state(True)
        self._set_progress(-1)

        def task():
            f = download_update(info, self._set_status, self._set_progress)
            if not f:
                self._set_progress(1.0); self._set_play_button_state(False); return
            cmd = apply_update_and_restart(f)
            if not cmd:
                self._set_status("❌ Не удалось применить обновление", "error")
                self._set_progress(1.0); self._set_play_button_state(False); return
            self._set_status("🔄 Перезапуск на новой версии...", "success")
            self.after(0, lambda: self._restart(cmd))
        threading.Thread(target=task, daemon=True).start()

    def _restart(self, cmd):
        cfg = load_config()
        cfg.update({"nickname": self.nickname_var.get(), "ram": str(self.ram_var.get()),
                    "java_path": self.java_var.get(), "graphics_preset": self.quality_var.get()})
        save_config(cfg)
        if self.rpc:
            try:
                self.rpc.clear(); self.rpc.close()
            except Exception:
                pass
        hide_mods()
        try:
            subprocess.Popen(cmd, creationflags=NO_WINDOW_FLAG)
        except Exception as e:
            logger.error(f"Перезапуск: {e}")
        self.destroy()
        os._exit(0)

    # ---------- диалоги ----------
    def _dialog(self, title, w, h, parent=None):
        parent = parent or self
        try:
            if not parent.winfo_exists():
                return None, None
        except tk.TclError:
            return None, None
        d = ctk.CTkToplevel(parent)
        d.title(title); d.geometry(f"{w}x{h}")
        d.minsize(min(w, 430), min(h, 260))
        d.configure(fg_color=self.colors["bg"])
        d.transient(parent); d.grab_set()
        parent.update_idletasks()
        d.geometry(f"+{parent.winfo_x() + parent.winfo_width() // 2 - w // 2}"
                   f"+{parent.winfo_y() + parent.winfo_height() // 2 - h // 2}")
        f = ctk.CTkFrame(d, fg_color=self.colors["panel"], corner_radius=16,
                         border_width=1, border_color=self.colors["border"])
        f.pack(fill="both", expand=True, padx=14, pady=14)
        return d, f

    def _restore_grab(self, parent):
        try:
            if parent.winfo_exists():
                parent.grab_set()
        except Exception:
            pass

    def _msg(self, title, message, kind="info", parent=None):
        d, f = self._dialog(title, 540, 390, parent)
        if d is None:
            return
        col = {"info": self.accent, "error": self.colors["err"], "warning": self.colors["warn"],
               "success": self.colors["ok"]}.get(kind, self.accent)
        ico = {"info": "ℹ️", "error": "❌", "warning": "⚠️", "success": "✅"}.get(kind, "ℹ️")
        ctk.CTkButton(f, text="Понятно", command=d.destroy, fg_color=self.accent,
                      hover_color=self.accent_hi, width=130, height=36, corner_radius=9,
                      font=self.font_b).pack(side="bottom", pady=(0, 12))
        ctk.CTkLabel(f, text=ico, font=("Segoe UI Emoji", 30), text_color=col).pack(pady=(10, 2))
        ctk.CTkLabel(f, text=title, font=self.font_h, text_color=self.colors["text"]).pack()
        b = ctk.CTkTextbox(f, height=175, font=self.font_t, fg_color=self.colors["card"],
                           text_color=self.colors["dim"], wrap="word", border_width=0, corner_radius=10)
        b.insert("0.0", message); b.configure(state="disabled")
        b.pack(fill="both", expand=True, padx=16, pady=10)
        d.bind("<Escape>", lambda e: d.destroy())
        d.wait_window()
        self._restore_grab(parent or self)

    def _confirm(self, title, message, parent=None):
        d, f = self._dialog(title, 520, 340, parent)
        if d is None:
            return False
        res = {"v": False}

        def yes():
            res["v"] = True; d.destroy()
        bf = ctk.CTkFrame(f, fg_color="transparent"); bf.pack(side="bottom", pady=(0, 12))
        ctk.CTkButton(bf, text="Да", command=yes, fg_color=self.colors["ok"], hover_color="#16a34a",
                      width=110, height=36, corner_radius=9, font=self.font_b).pack(side="left", padx=8)
        ctk.CTkButton(bf, text="Нет", command=d.destroy, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], width=110, height=36,
                      corner_radius=9, font=self.font_b).pack(side="left", padx=8)
        ctk.CTkLabel(f, text="❓", font=("Segoe UI Emoji", 30), text_color=self.accent).pack(pady=(10, 2))
        ctk.CTkLabel(f, text=title, font=self.font_h, text_color=self.colors["text"]).pack()
        b = ctk.CTkTextbox(f, height=140, font=self.font_t, fg_color=self.colors["card"],
                           text_color=self.colors["dim"], wrap="word", border_width=0, corner_radius=10)
        b.insert("0.0", message); b.configure(state="disabled")
        b.pack(fill="both", expand=True, padx=16, pady=10)
        d.bind("<Escape>", lambda e: d.destroy())
        d.wait_window()
        self._restore_grab(parent or self)
        return res["v"]

    # ---------- разметка ----------
    def _build(self):
        top = ctk.CTkFrame(self, fg_color="transparent", height=54)
        top.pack(fill="x", padx=24, pady=(12, 8)); top.pack_propagate(False)
        self.logo_dot = ctk.CTkFrame(top, fg_color=self.accent, width=10, height=10, corner_radius=5)
        self.logo_dot.pack(side="left", padx=(0, 10), pady=(6, 0))
        ctk.CTkLabel(top, text=LAUNCHER_NAME, font=self.font_logo,
                     text_color=self.colors["text"]).pack(side="left")
        self.ver_badge = ctk.CTkLabel(top, text=f"v{LAUNCHER_VERSION}", font=self.font_s,
                                      text_color=self.colors["dim2"])
        self.ver_badge.pack(side="left", padx=9, pady=(9, 0))
        for w in (self.ver_badge, self.logo_dot):
            w.bind("<Button-1>", self._admin_tap)
        self.bind_all(ADMIN_TRIGGER_HOTKEY, self._admin_hotkey)
        self.upd_btn = ctk.CTkButton(top, textvariable=self.upd_var, command=self._do_update,
                                     fg_color=self.colors["card"], hover_color=self.colors["card_hi"],
                                     font=self.font_s, height=30, width=150, corner_radius=9,
                                     state="disabled")
        self.upd_btn.pack(side="left", padx=12, pady=(4, 0))
        self.install_btn = ctk.CTkButton(top, text="📥 Установить", command=self._install_game,
                                         fg_color=self.accent, hover_color=self.accent_hi,
                                         font=self.font_b, width=148, height=34, corner_radius=9)
        self.install_btn.pack(side="right")
        self._accent_widgets.append(("fg", self.install_btn))

        main = ctk.CTkFrame(self, fg_color="transparent")
        main.pack(expand=True, fill="both", padx=24, pady=(0, 12))
        left = ctk.CTkFrame(main, fg_color=self.colors["panel"], corner_radius=16, width=282,
                            border_width=1, border_color=self.colors["border"])
        left.pack(side="left", fill="y", padx=(0, 16)); left.pack_propagate(False)
        head = ctk.CTkFrame(left, fg_color="transparent"); head.pack(fill="x", padx=16, pady=(14, 8))
        ctk.CTkLabel(head, text="📰 Лента", font=self.font_h,
                     text_color=self.colors["text"]).pack(side="left")
        self.news_count = ctk.CTkLabel(head, text=str(len(self.news_list)), font=self.font_s,
                                       text_color=self.colors["dim2"])
        self.news_count.pack(side="right")
        self.news_scroll = ctk.CTkScrollableFrame(left, fg_color="transparent",
                                                  scrollbar_button_color=self.colors["border"],
                                                  scrollbar_button_hover_color=self.accent)
        self.news_scroll.pack(fill="both", expand=True, padx=10, pady=(0, 8))
        self._accent_widgets.append(("scroll", self.news_scroll))
        self._rebuild_news()
        sf = ctk.CTkFrame(left, fg_color="transparent"); sf.pack(fill="x", padx=14, pady=(0, 14))
        self.social_buttons = []
        for soc in SOCIALS:
            b = ctk.CTkButton(sf, text=f"{soc.get('icon','')} {soc.get('name','')}",
                              fg_color=self.colors["card"], hover_color=self.colors["card_hi"],
                              font=self.font_t, height=32, corner_radius=9,
                              command=lambda u=soc.get("url", ""): webbrowser.open(u))
            b.pack(side="left", padx=(0, 8), fill="x", expand=True)
            self.social_buttons.append(b)

        right = ctk.CTkFrame(main, fg_color="transparent")
        right.pack(side="left", expand=True, fill="both")
        bottom = ctk.CTkFrame(right, fg_color=self.colors["panel"], height=84, corner_radius=16,
                              border_width=1, border_color=self.colors["border"])
        bottom.pack(fill="x", side="bottom", pady=(8, 0)); bottom.pack_propagate(False)
        inner = ctk.CTkFrame(bottom, fg_color="transparent")
        inner.pack(fill="both", expand=True, padx=18, pady=10)
        stf = ctk.CTkFrame(inner, fg_color="transparent"); stf.pack(side="left", fill="both", expand=True)
        self.status_var = ctk.StringVar(value="Готов к запуску")
        self.status_label = ctk.CTkLabel(stf, textvariable=self.status_var, font=self.font_t,
                                         text_color=self.colors["dim"], anchor="w")
        self.status_label.pack(anchor="w", pady=(2, 6))
        self.progress = ctk.CTkProgressBar(stf, height=8, progress_color=self.accent,
                                           fg_color=self.colors["card"], corner_radius=4)
        self.progress.pack(anchor="w", fill="x", padx=(0, 22)); self.progress.set(0)
        self._accent_widgets.append(("progress", self.progress))
        self.play_button = ctk.CTkButton(inner, text="▶  ИГРАТЬ", command=self._launch_game,
                                         fg_color=self.accent, hover_color=self.accent_hi,
                                         font=self.font_play, height=56, width=206, corner_radius=13)
        self.play_button.pack(side="right", padx=(10, 0))
        self._accent_widgets.append(("fg", self.play_button))

        self.scroll = ctk.CTkScrollableFrame(right, fg_color="transparent",
                                             scrollbar_button_color=self.colors["border"],
                                             scrollbar_button_hover_color=self.accent)
        self.scroll.pack(fill="both", expand=True)
        self._accent_widgets.append(("scroll", self.scroll))
        ctk.CTkLabel(self.scroll, text="ВЫБЕРИТЕ СБОРКУ", font=self.font_s,
                     text_color=self.colors["dim2"]).pack(anchor="w", pady=(0, 8))
        pf = ctk.CTkFrame(self.scroll, fg_color="transparent"); pf.pack(fill="x", pady=(0, 12))
        self.project_cards = {}
        for proj in PROJECTS:
            card = ctk.CTkFrame(pf, fg_color=self.colors["panel"], corner_radius=13, height=86,
                                border_width=1, border_color=self.colors["border"])
            card.pack(side="left", padx=(0, 10), fill="x", expand=True); card.pack_propagate(False)
            tr = ctk.CTkFrame(card, fg_color="transparent"); tr.pack(fill="x", padx=12, pady=(11, 0))
            ctk.CTkLabel(tr, text=proj.get("icon", "🎮"), font=("Segoe UI Emoji", 17)).pack(side="left")
            ctk.CTkLabel(tr, text=proj.get("name", "?"), font=self.font_b,
                         text_color=self.colors["text"]).pack(side="left", padx=7)
            ch = ctk.CTkFrame(card, fg_color="transparent"); ch.pack(fill="x", padx=12, pady=(4, 10))
            ctk.CTkLabel(ch, text=f" {proj.get('mc_version','?')} ", font=self.font_s,
                         fg_color=proj.get("color", "#222"), corner_radius=6,
                         text_color=proj.get("accent_hi", "#fff")).pack(side="left")
            ctk.CTkLabel(ch, text=f" {str(proj.get('mod_loader','forge')).upper()} ", font=self.font_s,
                         fg_color=self.colors["card"], corner_radius=6,
                         text_color=self.colors["dim"]).pack(side="left", padx=6)
            for w in [card, tr, ch] + list(tr.winfo_children()) + list(ch.winfo_children()):
                w.bind("<Button-1>", lambda e, p=proj: self._select_project(p))
                w.bind("<Enter>", lambda e, c=card, p=proj: c.configure(
                    fg_color=self.colors["card"]) if self.current_project is not p else None)
                w.bind("<Leave>", lambda e, c=card, p=proj: c.configure(
                    fg_color=self.colors["panel"]) if self.current_project is not p else None)
            self.project_cards[proj["id"]] = card

        self.banner_frame = ctk.CTkFrame(self.scroll, fg_color=self.colors["panel"], height=224,
                                         corner_radius=16, border_width=1,
                                         border_color=self.colors["border"])
        self.banner_frame.pack(fill="x", pady=(0, 12)); self.banner_frame.pack_propagate(False)
        self._draw_banner()

        st = ctk.CTkFrame(self.scroll, fg_color=self.colors["panel"], corner_radius=16,
                          border_width=1, border_color=self.colors["border"])
        st.pack(fill="x", pady=(0, 8))
        g = ctk.CTkFrame(st, fg_color="transparent"); g.pack(fill="x", padx=20, pady=15)
        g.columnconfigure(1, weight=1); R = 6

        ctk.CTkLabel(g, text="📂 Папка", font=self.font_b,
                     text_color=self.colors["text"]).grid(row=0, column=0, sticky="w", pady=R)
        wf = ctk.CTkFrame(g, fg_color="transparent")
        wf.grid(row=0, column=1, sticky="we", padx=(18, 0), pady=R)
        ctk.CTkEntry(wf, textvariable=self.work_var, font=self.font_s, height=32,
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=9).pack(side="left", fill="x", expand=True, padx=(0, 8))
        self.space_label = ctk.CTkLabel(wf, textvariable=self.space_var, font=self.font_s,
                                        text_color=self.colors["dim"], width=104)
        self.space_label.pack(side="left", padx=(0, 8))
        ctk.CTkButton(wf, text="📂", width=36, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9,
                      command=self._choose_work_dir).pack(side="left", padx=(0, 6))
        ctk.CTkButton(wf, text="🗔", width=36, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9,
                      command=lambda: open_file_explorer(P.game)).pack(side="left")

        ctk.CTkLabel(g, text="🎨 Графика", font=self.font_b,
                     text_color=self.colors["text"]).grid(row=1, column=0, sticky="w", pady=R)
        self.graphics_menu = ctk.CTkSegmentedButton(
            g, values=list(GRAPHICS_PRESETS.keys()), variable=self.quality_var,
            command=self._on_graphics_change,
            fg_color=self.colors["card"], selected_color=self.accent,
            selected_hover_color=self.accent_hi, unselected_color=self.colors["card"],
            unselected_hover_color=self.colors["card_hi"], text_color=self.colors["dim"],
            font=self.font_t, height=32, corner_radius=9)
        self.graphics_menu.grid(row=1, column=1, sticky="w", padx=(18, 0), pady=R)
        self._accent_widgets.append(("segment", self.graphics_menu))

        ctk.CTkLabel(g, text="👤 Никнейм", font=self.font_b,
                     text_color=self.colors["text"]).grid(row=2, column=0, sticky="w", pady=R)
        nf = ctk.CTkFrame(g, fg_color="transparent")
        nf.grid(row=2, column=1, sticky="we", padx=(18, 0), pady=R)
        ctk.CTkEntry(nf, textvariable=self.nickname_var, width=230, font=self.font_t, height=32,
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=9).pack(side="left")
        ctk.CTkLabel(nf, textvariable=self.ver_info_var, font=self.font_s,
                     text_color=self.colors["dim"], anchor="w").pack(side="left", padx=14)
        ctk.CTkButton(nf, text="🔄", width=34, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9,
                      command=self._force_refresh).pack(side="left")

        ctk.CTkLabel(g, text="💾 ОЗУ, ГБ", font=self.font_b,
                     text_color=self.colors["text"]).grid(row=3, column=0, sticky="w", pady=R)
        rf = ctk.CTkFrame(g, fg_color="transparent")
        rf.grid(row=3, column=1, sticky="we", padx=(18, 0), pady=R)
        self.ram_label = ctk.CTkLabel(rf, textvariable=self.ram_var, font=self.font_b,
                                      text_color=self.accent, width=26)
        self.ram_label.pack(side="left", padx=(0, 12))
        self._accent_widgets.append(("text", self.ram_label))
        self.ram_slider = ctk.CTkSlider(rf, from_=2, to=16, number_of_steps=14,
                                        variable=self.ram_var, button_color=self.accent,
                                        button_hover_color=self.accent_hi,
                                        progress_color=self.accent, fg_color=self.colors["card"],
                                        height=16, corner_radius=8)
        self.ram_slider.pack(side="left", fill="x", expand=True)
        self._accent_widgets.append(("slider", self.ram_slider))

        ctk.CTkLabel(g, text="☕ Java", font=self.font_b,
                     text_color=self.colors["text"]).grid(row=4, column=0, sticky="w", pady=R)
        jf = ctk.CTkFrame(g, fg_color="transparent")
        jf.grid(row=4, column=1, sticky="we", padx=(18, 0), pady=R)
        ctk.CTkEntry(jf, textvariable=self.java_var, font=self.font_s, height=32,
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=9).pack(side="left", fill="x", expand=True, padx=(0, 8))
        self.java_info = ctk.CTkLabel(jf, textvariable=self.java_info_var, font=self.font_s,
                                      text_color=self.colors["dim"], width=62)
        self.java_info.pack(side="left", padx=(0, 8))
        ctk.CTkButton(jf, text="📁", width=36, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9,
                      command=self._browse_java).pack(side="left")

    def _rebuild_news(self):
        for w in self.news_scroll.winfo_children():
            w.destroy()
        try:
            self.news_count.configure(text=str(len(self.news_list)))
        except Exception:
            pass
        for n in self.news_list:
            it = ctk.CTkFrame(self.news_scroll, fg_color=self.colors["card"], corner_radius=10)
            it.pack(fill="x", pady=3)
            ctk.CTkFrame(it, fg_color=self.accent if n.get("hot") else self.colors["dim2"],
                         width=3, height=1, corner_radius=2).pack(side="left", fill="y",
                                                                  padx=(7, 10), pady=9)
            tf = ctk.CTkFrame(it, fg_color="transparent")
            tf.pack(side="left", fill="x", expand=True, pady=9, padx=(0, 9))
            ctk.CTkLabel(tf, text=n.get("date", ""), font=self.font_s,
                         text_color=self.colors["dim2"], anchor="w").pack(fill="x")
            ctk.CTkLabel(tf, text=f"{n.get('icon','')} {n.get('title','')}", font=self.font_s,
                         text_color=self.colors["text"], anchor="w", justify="left",
                         wraplength=192).pack(fill="x", pady=(1, 0))
            ctk.CTkLabel(tf, text=n.get("desc", ""), font=self.font_s, text_color=self.colors["dim"],
                         wraplength=192, justify="left", anchor="w").pack(fill="x", pady=(2, 0))

    def _on_graphics_change(self, value):
        apply_graphics_preset(value)
        cfg = load_config(); cfg["graphics_preset"] = value; save_config(cfg)
        self._set_status(f"🎨 Пресет «{value}» записан в options.txt", "success")

    def _force_refresh(self):
        if not self.current_project:
            return
        self._set_status("🔄 Обновляю манифест и канал...", "info")

        def work():
            get_manifest(force=True)
            cfg = load_config()
            if cfg.get("channel_url"):
                pl, err = fetch_channel(cfg["channel_url"], force=True)
                if pl:
                    self.after(0, lambda: self._apply_channel(pl))
            vid, note = resolve_version(self.current_project.get("mc_version"), force=True)
            get_version_json(vid, force=True)
            self.after(0, lambda: self._refresh_version_info(self.current_project))
            self.after(0, self._refresh_space)
            self.after(0, lambda: self._set_status(f"✓ {vid}" + (f" — {note}" if note else ""),
                                                   "warn" if note else "success"))
        threading.Thread(target=work, daemon=True).start()

    def _refresh_space(self):
        free = disk_free(P.game)
        self.space_var.set(f"свободно {fmt_gb(free)}")
        try:
            self.space_label.configure(text_color=self.colors["err"]
                                       if 0 <= free < SPACE_FOR_INSTALL else self.colors["dim"])
        except Exception:
            pass

    def _refresh_version_info(self, proj):
        def work():
            vid, note = resolve_version(proj.get("mc_version", "1.20.1"))
            rj = required_java_for(vid)
            cfg = load_config(); cfg.setdefault("resolved_versions", {})[proj["id"]] = vid
            save_config(cfg)
            ld = "Forge " + proj.get("forge_version", "") if proj.get("mod_loader") == "forge" else "Vanilla"
            txt = f"{vid}  ·  {ld.strip()}  ·  Java {rj}" + ("  ⚠" if note else "")

            def upd():
                if self.current_project is proj:
                    self.ver_info_var.set(txt); self._refresh_java_info()
            self.after(0, upd)
        threading.Thread(target=work, daemon=True).start()

    def _choose_work_dir(self):
        if self.is_launching:
            self._msg("Занято", "Дождитесь завершения операции.", "warning"); return
        ch = filedialog.askdirectory(title="Куда ставить Minecraft и Java", initialdir=str(P.work))
        if not ch:
            return
        nw = Path(ch)
        if nw == P.work:
            return
        try:
            nw.mkdir(parents=True, exist_ok=True)
            pr = nw / ".jl_write_test"; pr.write_text("ok", encoding="utf-8"); pr.unlink()
        except Exception as e:
            self._msg("Папка недоступна", f"Не могу писать в {nw}:\n{e}", "error"); return
        old_d, old_g = P.data, P.game
        has = (old_g.exists() and any(old_g.iterdir())) or (old_d.exists() and any(old_d.iterdir()))
        move = False
        if has:
            move = self._confirm("Перенести файлы?",
                                 f"Сейчас: {P.work}\nНовая папка: {nw}\n"
                                 f"свободно {fmt_gb(disk_free(nw))}\n\n"
                                 f"Перенести скачанное? «Нет» — начать заново, старое останется.")
        self._set_status("📂 Переношу..." if move else "📂 Меняю папку...", "warning")
        self._set_progress(-1); self._set_play_button_state(True)

        def task():
            err = None
            if move:
                for src in (old_g, old_d):
                    if not src.exists():
                        continue
                    dst = nw / src.name
                    try:
                        if dst.exists():
                            for item in src.iterdir():
                                t = dst / item.name
                                if t.exists():
                                    shutil.rmtree(t, ignore_errors=True) if t.is_dir() else t.unlink()
                                shutil.move(str(item), str(t))
                        else:
                            dst.parent.mkdir(parents=True, exist_ok=True)
                            shutil.move(str(src), str(dst))
                    except Exception as e:
                        err = e; logger.error(f"Перенос {src}: {e}"); break
            if err is None:
                P.save_work(nw); P.ensure(); rebind_logging()
                _manifest_mem.update({"data": None, "ts": 0.0}); _vjson_mem.clear()
                logger.info(f"Рабочая папка: {P.work}")

            def done():
                self.work_var.set(str(P.work)); self._refresh_space()
                self._set_progress(1.0); self._set_play_button_state(False)
                if err is not None:
                    self._set_status("❌ Перенос не завершён", "error")
                    self._msg("Перенос не удался", f"{err}\n\nПапка осталась прежней.", "error")
                else:
                    self._set_status(f"✓ {P.work} · {fmt_gb(disk_free(P.game))}", "success")
                    if self.current_project:
                        self._refresh_version_info(self.current_project)
            self.after(0, done)
        threading.Thread(target=task, daemon=True).start()

    # ---------- баннер ----------
    def _draw_banner(self):
        for w in self.banner_frame.winfo_children():
            w.destroy()
        p = self.current_project
        if not p:
            ctk.CTkLabel(self.banner_frame, text="Выберите сборку", font=self.font_h,
                         text_color=self.colors["dim"]).pack(expand=True); return
        cv = tk.Canvas(self.banner_frame, bg=p.get("color", "#222"), highlightthickness=0, bd=0)
        cv.pack(fill="both", expand=True, padx=2, pady=2)
        c1 = self._rgb(p.get("color", "#222")); c2 = self._rgb(p.get("color2", "#555"))
        {"fantasy": self._bg_fantasy, "industrial": self._bg_industrial,
         "nature": self._bg_nature, "anarchy": self._bg_anarchy}.get(
            p.get("bg_pattern"), self._grad_only)(cv, c1, c2)
        cv.create_text(104, 112, text=p.get("icon", "🎮"), font=("Segoe UI Emoji", 60), fill="#fff")
        cv.create_text(196, 82, text=p.get("name", ""), font=("Segoe UI", 34, "bold"),
                       fill="#fff", anchor="w")
        cv.create_text(198, 126, text=p.get("full_desc", ""), font=("Segoe UI", 13),
                       fill="#e6e8f0", anchor="w", width=600)
        x = 198
        for tag in p.get("tags", []):
            w = 16 + len(tag) * 8
            cv.create_rectangle(x, 160, x + w, 186, fill="#000",
                                outline=p.get("accent_hi", "#fff"), width=1)
            cv.create_text(x + w / 2, 173, text=tag, font=("Segoe UI", 10, "bold"),
                           fill=p.get("accent_hi", "#fff"))
            x += w + 9
        cv.create_text(198, 202, text=f"Minecraft {p.get('mc_version','?')}",
                       font=("Segoe UI", 10), fill="#b9bdcc", anchor="w")

    def _grad(self, cv, c1, c2):
        for y in range(232):
            r = y / 232
            col = [int(c1[i] * (1 - r) + c2[i] * r) for i in range(3)]
            cv.create_line(0, y, 1500, y, fill="#%02x%02x%02x" % tuple(col))

    def _grad_only(self, cv, c1, c2):
        self._grad(cv, c1, c2)

    def _bg_fantasy(self, cv, c1, c2):
        self._grad(cv, c1, c2)
        for _ in range(70):
            x, y, s = random.randint(0, 1500), random.randint(0, 232), random.randint(1, 3)
            cv.create_oval(x, y, x + s, y + s, fill="#fff", outline="")

    def _bg_industrial(self, cv, c1, c2):
        self._grad(cv, c1, c2)
        for x in range(0, 1500, 56):
            cv.create_line(x, 0, x, 232, fill="#1c0a02")
        for y in range(0, 232, 56):
            cv.create_line(0, y, 1500, y, fill="#1c0a02")

    def _bg_nature(self, cv, c1, c2):
        self._grad(cv, c1, c2)
        for y in range(0, 232, 36):
            pts = []
            for x in range(0, 1500, 20):
                pts.extend([x, y + 13 * ((x // 20) % 2)])
            cv.create_line(pts, fill="#02201d")

    def _bg_anarchy(self, cv, c1, c2):
        self._grad(cv, c1, c2)
        for _ in range(26):
            x, y = random.randint(60, 1440), random.randint(20, 210)
            pts = [x, y]
            for _ in range(random.randint(3, 8)):
                x += random.randint(-44, 44); y += random.randint(-30, 48)
                pts.extend([x, y])
            cv.create_line(pts, fill="#ef4444", width=random.randint(1, 3), smooth=True)

    def _rgb(self, h):
        h = str(h).lstrip("#")
        if len(h) != 6:
            return (34, 34, 34)
        return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))

    # ---------- состояние ----------
    def _apply_accent(self):
        for kind, w in self._accent_widgets:
            try:
                if kind == "fg":
                    w.configure(fg_color=self.accent, hover_color=self.accent_hi)
                elif kind == "text":
                    w.configure(text_color=self.accent)
                elif kind == "progress":
                    w.configure(progress_color=self.accent)
                elif kind == "segment":
                    w.configure(selected_color=self.accent, selected_hover_color=self.accent_hi)
                elif kind == "slider":
                    w.configure(button_color=self.accent, button_hover_color=self.accent_hi,
                                progress_color=self.accent)
                elif kind == "scroll":
                    w.configure(scrollbar_button_hover_color=self.accent)
            except Exception:
                pass
        try:
            self.logo_dot.configure(fg_color=self.accent)
        except Exception:
            pass

    def _refresh_java_info(self):
        p = self.java_var.get().strip()
        v = get_java_version(p) if p and Path(p).exists() else 0
        req = (required_java_for(resolved_version_for(self.current_project), allow_network=False)
               if self.current_project else 17)
        if v >= req:
            self.java_info_var.set(f"{v} ✓"); self.java_info.configure(text_color=self.colors["ok"])
        elif v:
            self.java_info_var.set(f"{v} / {req}"); self.java_info.configure(text_color=self.colors["warn"])
        else:
            self.java_info_var.set(f"нужна {req}"); self.java_info.configure(text_color=self.colors["err"])

    def _select_project(self, proj):
        self.current_project = proj
        self._java_autofix_done = False
        self.accent = proj.get("accent", "#6366f1")
        self.accent_hi = proj.get("accent_hi", "#818cf8")
        for pid, card in self.project_cards.items():
            card.configure(fg_color=self.colors["card"] if pid == proj["id"] else self.colors["panel"],
                           border_color=self.accent if pid == proj["id"] else self.colors["border"])
        self._apply_accent(); self._draw_banner()
        self.ver_info_var.set(f"{proj.get('mc_version','?')}  ·  уточняю…")
        j = find_java(required_java_for(resolved_version_for(proj), allow_network=False))
        if j:
            self.java_var.set(j)
        self._refresh_java_info(); self._refresh_version_info(proj); self._refresh_space()
        self._set_status(f"{proj.get('name','')} · Minecraft {proj.get('mc_version','?')}", "info")
        self._update_rpc(state="В главном меню", details=f"Сборка {proj.get('name','')}")

    def _set_progress(self, value, max_value=1.0):
        def u():
            try:
                if value == -1:
                    self.progress.configure(mode="indeterminate"); self.progress.start()
                else:
                    self.progress.stop(); self.progress.configure(mode="determinate")
                    self.progress.set(max(0.0, min(1.0, value / max_value if max_value else 0)))
            except tk.TclError:
                pass
        self.after(0, u)

    def _set_play_button_state(self, busy):
        def u():
            self.is_launching = busy
            try:
                if busy:
                    self.play_button.configure(text="⏳ ЗАГРУЗКА...", fg_color=self.colors["card"],
                                               state="disabled")
                    self.install_btn.configure(state="disabled")
                else:
                    self.play_button.configure(text="▶  ИГРАТЬ", fg_color=self.accent, state="normal")
                    self.install_btn.configure(state="normal")
            except tk.TclError:
                pass
        self.after(0, u)

    def _browse_java(self):
        p = filedialog.askopenfilename(title="Выберите java",
                                       filetypes=[("Java", "*.exe" if platform.system() == "Windows" else "*")])
        if p and is_java_executable(p):
            v = get_java_version(p)
            self.java_var.set(p)
            cfg = load_config(); cfg["java_path"] = p
            cfg.setdefault("java_paths", {})[str(v)] = p; save_config(cfg)
            self._refresh_java_info(); self._set_status(f"☕ Java {v} выбрана", "success")

    def _set_status(self, msg, lvl="info"):
        def u():
            cols = {"info": self.colors["dim"], "success": self.colors["ok"],
                    "warning": self.colors["warn"], "error": self.colors["err"]}
            try:
                self.status_var.set(msg)
                self.status_label.configure(text_color=cols.get(lvl, cols["info"]))
            except tk.TclError:
                pass
        self.after(0, u)

    def _update_rpc(self, state="", details="", start_time=None):
        if self.rpc:
            try:
                self.rpc.update(state=state, details=details, large_image="logo",
                                large_text=LAUNCHER_NAME, start=start_time)
            except Exception:
                pass

    # ---------- установка / запуск ----------
    def _install_game(self):
        if self.is_launching or not self.current_project:
            return
        proj = self.current_project
        free = disk_free(P.game)
        if 0 <= free < SPACE_FOR_INSTALL:
            self._set_status(f"❌ {P.game} — {fmt_gb(free)}, нужно {fmt_gb(SPACE_FOR_INSTALL)}. Смените 📂",
                             "error"); return
        self._set_status("📥 Установка...", "warning")
        self._set_progress(-1); self._set_play_button_state(True)
        self._update_rpc(state="Устанавливает", details=proj.get("name", ""))

        def task():
            ok = install_game(proj, self._set_status, self._set_progress)
            self._set_status(f"✅ {resolved_version_for(proj)} готова" if ok else "❌ Ошибка установки",
                             "success" if ok else "error")
            self._set_progress(1.0); self._set_play_button_state(False)
            self.after(0, self._refresh_space)
            self.after(0, lambda: self._refresh_version_info(proj))
        threading.Thread(target=task, daemon=True).start()

    def _launch_game(self):
        if not self.current_project or self.is_launching:
            return
        proj = self.current_project
        vid = resolved_version_for(proj)
        if not find_game_version(proj):
            self._set_status(f"❌ {vid} не установлена в {P.game}", "error"); return
        free = disk_free(P.game)
        if 0 <= free < SPACE_FOR_LAUNCH:
            self._set_status(f"❌ Нет места: {fmt_gb(free)}", "error"); return
        req = required_java_for(vid, allow_network=False)
        java = self.java_var.get().strip()
        if not java or not Path(java).exists() or get_java_version(java) < req:
            java = find_java(req)
        if not java:
            if self._java_autofix_done:
                self._set_status(f"❌ Нужна Java {req}, укажите путь 📁", "error")
                self._set_play_button_state(False); return
            self._java_autofix_done = True
            self._set_status(f"📥 Установка Java {req}...", "warning")
            self._set_progress(-1); self._set_play_button_state(True)

            def di():
                p = install_java(req, self._set_status)
                if p and get_java_version(p) >= req:
                    def cont():
                        self.java_var.set(p); self._refresh_java_info()
                        self._set_play_button_state(False); self._launch_game()
                    self.after(0, cont)
                else:
                    self._set_status(f"❌ Java {req} недоступна", "error")
                    self._set_progress(1.0); self._set_play_button_state(False)
            threading.Thread(target=di, daemon=True).start()
            return
        self.java_var.set(java); self._refresh_java_info()
        cfg = load_config()
        cfg.update({"nickname": self.nickname_var.get(), "ram": str(self.ram_var.get()),
                    "java_path": java, "graphics_preset": self.quality_var.get()})
        cfg.setdefault("java_paths", {})[str(req)] = java
        save_config(cfg); apply_graphics_preset(self.quality_var.get())
        self._set_play_button_state(True); self._set_progress(-1)

        def task():
            try:
                if proj.get("mod_loader") == "forge":
                    prepare_mods(self._set_status)
                    clean, viol = check_mods_integrity(self._set_status)
                    if not clean:
                        txt = ("* Санс недоволен.\n\n" +
                               "\n".join(f"  {v['message']}" for v in viol[:6]) + "\n\n* убери лишнее.")
                        self.after(0, lambda: self._msg("💀 ПРОВЕРКА МОДОВ", txt, "error"))
                        self._set_status("❌ МОДЫ НЕ ПРОШЛИ ПРОВЕРКУ", "error")
                        purge_mods(); self._set_progress(1.0); self._set_play_button_state(False); return
                iid = find_game_version(proj)
                self._set_status(f"🎮 Запуск {iid}...", "success")
                cmd = get_minecraft_command(proj, self.nickname_var.get(), str(self.ram_var.get()), java)
                if not cmd:
                    self._set_status("❌ Команда запуска не собрана", "error")
                    self._set_progress(1.0); self._set_play_button_state(False); return
                logger.info(f"Запуск {iid} | Java {get_java_version(java)} | {P.game}")
                lp = P.game_logs / f"game_{datetime.now().strftime('%Y%m%d_%H%M%S')}.log"
                lp.parent.mkdir(parents=True, exist_ok=True)
                with open(lp, "w", encoding="utf-8") as lf:
                    pr = subprocess.Popen(cmd, cwd=str(P.game), stdout=lf,
                                          stderr=subprocess.STDOUT, creationflags=NO_WINDOW_FLAG)
                    self._update_rpc(state=f"Играет в {proj.get('name','')}",
                                     details=f"Minecraft {iid}", start_time=int(time.time()))
                    self._set_status(f"🎮 Игра запущена · {self.nickname_var.get()}", "success")
                    self._set_progress(1.0)
                    rc = pr.wait()
                if rc == 0:
                    self._set_status("✅ Игра завершена штатно", "success")
                else:
                    self._set_status(f"⚠️ Игра вылетела (код {rc})", "error")
                    try:
                        with open(lp, encoding="utf-8", errors="ignore") as fh:
                            tail = "".join(fh.readlines()[-18:])
                    except Exception:
                        tail = "Лог недоступен."
                    self.after(0, lambda: self._msg("Игра вылетела",
                                                    f"Код: {rc}\n\n{tail}\n\nЛог: {lp}", "error"))
                if proj.get("mod_loader") == "forge":
                    hide_mods()
                self._update_rpc(state="В главном меню", details=proj.get("name", ""))
            except Exception as e:
                logger.error(f"Запуск: {e}", exc_info=True)
                self._set_status(f"❌ {str(e)[:120]}", "error")
            finally:
                self._set_progress(1.0); self._set_play_button_state(False)
                self.after(0, self._refresh_space)
        threading.Thread(target=task, daemon=True).start()

    # ---------- скрытый вход ----------
    def _admin_tap(self, event=None):
        now = time.time()
        clicks = [t for t in self._admin_clicks if now - t <= ADMIN_TRIGGER_WINDOW]
        clicks.append(now)
        self._admin_clicks = clicks
        if len(clicks) >= ADMIN_TRIGGER_CLICKS:
            self._admin_clicks = []
            self._admin_login()

    def _admin_hotkey(self, event=None):
        self._admin_clicks = []
        self._admin_login()
        return "break"

    def _admin_login(self):
        d, f = self._dialog("Авторизация", 400, 250)
        if d is None:
            return
        pwd = ctk.StringVar(); res = {"p": None}

        def submit(ev=None):
            res["p"] = pwd.get(); d.destroy()
        bf = ctk.CTkFrame(f, fg_color="transparent"); bf.pack(side="bottom", pady=(0, 14))
        ctk.CTkButton(bf, text="Войти", command=submit, fg_color=self.accent,
                      hover_color=self.accent_hi, width=104, height=34, corner_radius=9,
                      font=self.font_b).pack(side="left", padx=8)
        ctk.CTkButton(bf, text="Отмена", command=d.destroy, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], width=104, height=34,
                      corner_radius=9, font=self.font_b).pack(side="left", padx=8)
        ctk.CTkLabel(f, text="🔐", font=("Segoe UI Emoji", 28)).pack(pady=(12, 2))
        ctk.CTkLabel(f, text="Пароль или ключ восстановления", font=self.font_h,
                     text_color=self.colors["text"]).pack()
        e = ctk.CTkEntry(f, textvariable=pwd, show="*", width=260, height=36,
                         fg_color=self.colors["card"], border_color=self.colors["border"],
                         corner_radius=9, font=self.font_t)
        e.pack(pady=12); e.focus_set()
        e.bind("<Return>", submit); d.bind("<Escape>", lambda ev: d.destroy())
        d.wait_window()
        if res["p"] is None:
            return
        if admin_check(res["p"]):
            self.is_admin = True
            recovery_key()
            self._open_admin_panel()
        else:
            self._msg("💀 Доступ запрещён", "Неверный пароль.", "error")

    # ---------- админка ----------
    def _open_admin_panel(self):
        win = ctk.CTkToplevel(self)
        win.title("Админ-панель"); win.geometry("1180x780"); win.minsize(960, 620)
        win.configure(fg_color=self.colors["bg"]); win.transient(self); win.grab_set()
        header = ctk.CTkFrame(win, fg_color="transparent", height=54)
        header.pack(fill="x", padx=20, pady=(14, 0))
        ctk.CTkLabel(header, text="Админ-панель", font=self.font_logo,
                     text_color=self.colors["text"]).pack(side="left")
        tb = ctk.CTkFrame(header, fg_color="transparent"); tb.pack(side="right")
        for txt, getter, w in [("📁 Архив", lambda: P.archive, 104),
                               ("📁 Логи", lambda: P.game_logs, 96),
                               ("📁 Зависим.", lambda: P.deps_logs, 110)]:
            ctk.CTkButton(tb, text=txt, command=lambda g=getter: open_file_explorer(g()),
                          fg_color=self.colors["panel"], hover_color=self.colors["card"],
                          font=self.font_t, height=34, width=w, corner_radius=9,
                          border_width=1, border_color=self.colors["border"]).pack(side="left", padx=3)

        chf = ctk.CTkFrame(win, fg_color=self.colors["panel"], corner_radius=14,
                           border_width=1, border_color=self.colors["border"])
        chf.pack(fill="x", padx=20, pady=(10, 0))
        row = ctk.CTkFrame(chf, fg_color="transparent"); row.pack(fill="x", padx=16, pady=12)
        ctk.CTkLabel(row, text="📡 Канал", font=self.font_b,
                     text_color=self.colors["text"]).pack(side="left")
        cfg0 = load_config()
        curl = ctk.StringVar(value=cfg0.get("channel_url", ""))
        ctk.CTkEntry(row, textvariable=curl, font=self.font_s, height=32,
                     placeholder_text="https://…/channel.json",
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=9).pack(side="left", fill="x", expand=True, padx=10)
        auto_var = ctk.BooleanVar(value=cfg0.get("auto_update", True))

        def save_channel():
            c = load_config(); c["channel_url"] = curl.get().strip()
            c["auto_update"] = bool(auto_var.get()); save_config(c)
            self._msg("Канал сохранён", f"URL: {c['channel_url'] or '(пусто)'}\n"
                      f"Автообновление: {'вкл' if c['auto_update'] else 'выкл'}", "success", win)

        def check_now():
            u = curl.get().strip()
            if not u:
                self._msg("Канал", "Сначала укажите URL манифеста.", "warning", win); return
            c = load_config(); c["channel_url"] = u; c["auto_update"] = bool(auto_var.get())
            save_config(c)

            def w():
                pl, err = fetch_channel(u, force=True)
                if pl:
                    self.after(0, lambda: self._apply_channel(pl))
                    self.after(0, lambda: self._msg("Канал", "Манифест получен и применён.",
                                                    "success", win))
                else:
                    self.after(0, lambda: self._msg("Канал", f"Ошибка: {err}", "error", win))
            threading.Thread(target=w, daemon=True).start()

        def do_rollback():
            if self._confirm("Откат", "Вернуть предыдущую версию лаунчера?", win):
                ok, m = rollback_update()
                self._msg("Откат", m, "success" if ok else "error", win)

        ctk.CTkCheckBox(row, text="авто", variable=auto_var, font=self.font_s,
                        width=60).pack(side="left", padx=(0, 8))
        ctk.CTkButton(row, text="💾", width=38, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9,
                      command=save_channel).pack(side="left", padx=3)
        ctk.CTkButton(row, text="Проверить", width=92, height=32, fg_color=self.accent,
                      hover_color=self.accent_hi, corner_radius=9, font=self.font_s,
                      command=check_now).pack(side="left", padx=3)
        ctk.CTkButton(row, text="↩ Откат", width=84, height=32, fg_color="#475569",
                      hover_color="#334155", corner_radius=9, font=self.font_s,
                      command=do_rollback).pack(side="left", padx=3)

        lf = ctk.CTkScrollableFrame(win, fg_color=self.colors["panel"], corner_radius=16,
                                    border_width=1, border_color=self.colors["border"],
                                    scrollbar_button_color=self.colors["border"],
                                    scrollbar_button_hover_color=self.accent)
        lf.pack(fill="both", expand=True, padx=20, pady=12)
        hr = ctk.CTkFrame(lf, fg_color="transparent"); hr.pack(fill="x", pady=(0, 8), padx=8)
        for t, w in [("ID (Vault)", 116), ("Оригинальное имя", 420)]:
            ctk.CTkLabel(hr, text=t, width=w, anchor="w", font=self.font_b,
                         text_color=self.colors["dim2"]).pack(side="left")
        ctk.CTkLabel(hr, text="Размер", width=80, anchor="e", font=self.font_b,
                     text_color=self.colors["dim2"]).pack(side="right")
        rows, sel = [], {"id": None, "name": None}

        def refresh_list():
            if not win.winfo_exists():
                return
            for w in lf.winfo_children():
                if w != hr:
                    w.destroy()
            rows.clear()
            files = sorted(P.vault.glob("*.enc"))
            if not files:
                ctk.CTkLabel(lf, text="Хранилище пусто — «➕ Мод».", font=self.font_t,
                             text_color=self.colors["dim"]).pack(pady=20)
                return
            for f in files:
                orig = get_vault_mod_name(f)
                if not orig:
                    continue
                size = round(f.stat().st_size / 1048576, 2)
                row = ctk.CTkFrame(lf, fg_color="transparent", height=38)
                row.pack(fill="x", pady=2, padx=4); row.pack_propagate(False)
                inner = ctk.CTkFrame(row, fg_color="transparent", corner_radius=9)
                inner.pack(fill="both", expand=True)
                ctk.CTkLabel(inner, text=f.name, width=116, anchor="w", font=self.font_t,
                             text_color=self.colors["dim2"]).pack(side="left", padx=10)
                ctk.CTkLabel(inner, text=orig, width=420, anchor="w", font=self.font_t,
                             text_color=self.colors["text"]).pack(side="left", padx=10)
                ctk.CTkLabel(inner, text=f"{size} MB", width=80, anchor="e", font=self.font_t,
                             text_color=self.colors["dim"]).pack(side="right", padx=10)

                def enter(e, r=inner):
                    if sel["id"] != getattr(r, "_vid", None):
                        r.configure(fg_color=self.colors["card"])

                def leave(e, r=inner):
                    if sel["id"] != getattr(r, "_vid", None):
                        r.configure(fg_color="transparent")

                def click(e, r=inner, vid=f.name, on=orig):
                    for rr in rows:
                        rr.configure(fg_color="transparent")
                    r.configure(fg_color=self.colors["card_hi"])
                    sel["id"] = vid; sel["name"] = on
                inner._vid = f.name
                for w in [inner] + list(inner.winfo_children()):
                    w.bind("<Enter>", enter); w.bind("<Leave>", leave); w.bind("<Button-1>", click)
                rows.append(inner)
        refresh_list()

        dpf = ctk.CTkFrame(win, fg_color="transparent")
        dsl = ctk.CTkLabel(dpf, text="", font=self.font_t, text_color=self.colors["text"])
        dsl.pack(anchor="w")
        dp = ctk.CTkProgressBar(dpf, height=8, progress_color=self.accent,
                                fg_color=self.colors["card"], corner_radius=4)
        dp.pack(fill="x", pady=(4, 0)); dp.set(0)
        bf = ctk.CTkFrame(win, fg_color="transparent"); bf.pack(fill="x", padx=20, pady=(0, 16))

        def ui(fn):
            try:
                if win.winfo_exists():
                    win.after(0, fn)
            except tk.TclError:
                pass

        def add_mod():
            fp = filedialog.askopenfilename(title="Выберите мод",
                                            filetypes=[("Minecraft Mod", "*.jar")], parent=win)
            if not fp:
                return
            src = Path(fp)
            idx = max([int(f.stem.split("_")[1]) for f in P.vault.glob("mod_*.enc")
                       if f.stem.split("_")[1].isdigit()] + [0]) + 1
            try:
                encrypt_mod(src, P.vault / f"mod_{idx:04d}.enc")
                shutil.copy2(src, P.archive / src.name)
                generate_whitelist_from_vault(); refresh_list()
                self._msg("Готово", f"{src.name} добавлен.", "success", win)
            except Exception as e:
                self._msg("Ошибка", str(e), "error", win)

        def delete_mod():
            if not sel["id"]:
                self._msg("Ничего не выбрано", "Кликните строку мода.", "info", win); return
            if self._confirm("Удаление", f"Удалить {sel['name']}?", win):
                for p in [P.vault / sel["id"], P.mods / sel["name"], P.mods_hidden / sel["name"]]:
                    if p.exists():
                        try:
                            p.unlink()
                        except Exception:
                            pass
                sel["id"] = None; generate_whitelist_from_vault(); refresh_list()

        def rebuild_wl():
            if self._confirm("Пересборка", "Пересобрать whitelist из хранилища?", win):
                n = len(generate_whitelist_from_vault())
                self._msg("Готово", f"Whitelist: {n} модов.", "success", win)

        def clear_cache():
            if self._confirm("Очистка", "Удалить расшифрованные .jar?", win):
                purge_mods(); self._msg("Готово", "Кеш очищен.", "success", win)

        def export_mods():
            items = []
            for vf in sorted(P.vault.glob("*.enc")):
                n = get_vault_mod_name(vf)
                if n and (P.archive / n).exists():
                    items.append({"name": n, "sha1": _helper.get_sha1_hash(str(P.archive / n)),
                                  "url": ""})
            P.mods_export.write_text(json.dumps(items, indent=2, ensure_ascii=False), encoding="utf-8")
            self._msg("Экспорт модов",
                      f"{len(items)} записей → {P.mods_export}\n\n"
                      f"Файлы лежат в {P.archive}. Положите их в папку mods/ рядом с publish.py.",
                      "success", win)

        def change_pw():
            dd, ff = self._dialog("Смена пароля", 420, 340, win)
            if dd is None:
                return
            old, new1, new2 = ctk.StringVar(), ctk.StringVar(), ctk.StringVar()
            box = ctk.CTkFrame(ff, fg_color="transparent"); box.pack(side="bottom", pady=(0, 12))
            err = ctk.CTkLabel(ff, text="", font=self.font_s, text_color=self.colors["err"])

            def save():
                if not admin_check(old.get()):
                    err.configure(text="Текущий пароль неверный"); return
                if len(new1.get()) < 6:
                    err.configure(text="Минимум 6 символов"); return
                if new1.get() != new2.get():
                    err.configure(text="Пароли не совпадают"); return
                admin_set(new1.get()); dd.destroy()
                self._msg("Готово", "Пароль изменён.", "success", win)
            ctk.CTkButton(box, text="Сохранить", command=save, fg_color=self.colors["ok"],
                          hover_color="#16a34a", width=120, height=34, corner_radius=9,
                          font=self.font_b).pack(side="left", padx=6)
            ctk.CTkButton(box, text="Отмена", command=dd.destroy, fg_color=self.colors["card"],
                          hover_color=self.colors["card_hi"], width=100, height=34,
                          corner_radius=9, font=self.font_b).pack(side="left", padx=6)
            ctk.CTkLabel(ff, text="🔑 Смена пароля", font=self.font_h,
                         text_color=self.colors["text"]).pack(pady=(12, 6))
            for ph, var in [("Текущий пароль", old), ("Новый пароль", new1), ("Повторите новый", new2)]:
                ctk.CTkEntry(ff, textvariable=var, show="*", width=260, height=34,
                             placeholder_text=ph, fg_color=self.colors["card"],
                             border_color=self.colors["border"], corner_radius=9,
                             font=self.font_t).pack(pady=3)
            err.pack(pady=(6, 0))
            ctk.CTkLabel(ff, text=f"Ключ: {recovery_key()}", font=self.font_s,
                         text_color=self.colors["dim"]).pack(pady=(8, 0))
            dd.bind("<Escape>", lambda e: dd.destroy())
            dd.wait_window()
            self._restore_grab(win)

        def show_recovery():
            self._msg("Ключ восстановления",
                      f"{recovery_key()}\n\n"
                      f"Вводится в поле пароля вместо пароля.\n"
                      f"Хранится в {P.config}\n\n"
                      f"Сохрани отдельно — выручит, если забудешь пароль.", "info", win)

        def check_deps():
            mc = resolved_version_for(self.current_project) if self.current_project else "1.20.1"

            def work():
                ui(lambda: dpf.pack(fill="x", padx=20, pady=(0, 10), before=bf))
                ui(lambda: dsl.configure(text="💀 Читаю моды..."))
                temp = P.game / "_dep_check"
                shutil.rmtree(temp, ignore_errors=True); temp.mkdir(parents=True, exist_ok=True)
                inst, prov = [], set()
                vfs = list(P.vault.glob("*.enc"))
                for i, vf in enumerate(vfs):
                    ui(lambda i=i: dsl.configure(text=f"💀 {vfs[i].name} ({i+1}/{len(vfs)})"))
                    ui(lambda p=(i + 1) / max(1, len(vfs)): dp.set(p))
                    try:
                        n = get_vault_mod_name(vf)
                        if not n:
                            continue
                        tp = temp / n; decrypt_mod(vf, tp); inst.append((n, tp))
                        with zipfile.ZipFile(tp) as jar:
                            if "META-INF/mods.toml" in jar.namelist():
                                c = jar.read("META-INF/mods.toml").decode("utf-8", "ignore")
                                s = re.search(r"\[\[mods\]\](.*?)(?=\[\[|\Z)", c, re.DOTALL)
                                if s:
                                    m = re.search(r'modId\s*=\s*"([^"]+)"', s.group(1))
                                    if m:
                                        prov.add(m.group(1).strip())
                    except Exception:
                        pass
                missing, ids = [], []
                for n, tp in inst:
                    try:
                        with zipfile.ZipFile(tp) as jar:
                            if "META-INF/mods.toml" not in jar.namelist():
                                continue
                            c = jar.read("META-INF/mods.toml").decode("utf-8", "ignore")
                            for b in re.findall(r"\[\[dependencies\..*?\]\](.*?)(?=\[\[|\Z)", c, re.DOTALL):
                                mid = re.search(r'modId\s*=\s*"([^"]+)"', b)
                                man = re.search(r"mandatory\s*=\s*(true|false)", b)
                                if mid and man and man.group(1).lower() == "true":
                                    d = mid.group(1).strip()
                                    if d not in ("minecraft", "forge", "neoforge", "java") \
                                            and d not in prov and d not in ids:
                                        ids.append(d); missing.append(f"{n} → {d}")
                    except Exception:
                        pass
                shutil.rmtree(temp, ignore_errors=True)
                ui(lambda: dp.set(1.0))
                if missing:
                    try:
                        (P.deps_logs / f"missing_{datetime.now().strftime('%Y%m%d_%H%M%S')}.txt"
                         ).write_text("\n".join(missing), encoding="utf-8")
                    except Exception:
                        pass

                    def ask():
                        if self._confirm("Зависимости",
                                         "Отсутствуют:\n\n" + "\n".join(missing) +
                                         f"\n\nСкачать под {mc}?", win):
                            start_dl(ids, mc)
                        else:
                            try:
                                win.after(600, dpf.pack_forget)
                            except tk.TclError:
                                pass
                    ui(ask)
                else:
                    ui(lambda: self._msg("Зависимости", "Все на месте.", "success", win))
                    try:
                        win.after(1000, dpf.pack_forget)
                    except tk.TclError:
                        pass

            def start_dl(ids, mc):
                def dl():
                    ok, bad = [], []
                    for i, d in enumerate(ids):
                        ui(lambda d=d, i=i: dsl.configure(text=f"📥 {d} ({i+1}/{len(ids)})"))
                        (ok if download_dependency_cascade(d, mc) else bad).append(d)
                        ui(lambda p=(i + 1) / len(ids): dp.set(p))
                    if ok:
                        generate_whitelist_from_vault(); ui(refresh_list)
                    m = f"Успешно ({len(ok)}):\n" + ("\n".join(ok) or "нет")
                    if bad:
                        m += f"\n\nНе найдено ({len(bad)}):\n" + "\n".join(bad)
                    ui(lambda: self._msg("Результат", m, "success" if ok else "warning", win))
                    try:
                        win.after(1200, dpf.pack_forget)
                    except tk.TclError:
                        pass
                threading.Thread(target=dl, daemon=True).start()
            threading.Thread(target=work, daemon=True).start()

        for txt, cmd, fg, hv, w, tc in [
            ("📰 Новости", lambda: self._open_news_editor(win), "#0ea5e9", "#0284c7", 116, None),
            ("🔑 Пароль", change_pw, "#334155", "#1e293b", 104, None),
            ("🗝 Ключ", show_recovery, "#334155", "#1e293b", 92, None),
            ("➕ Мод", add_mod, self.colors["ok"], "#16a34a", 96, None),
            ("❌ Удалить", delete_mod, self.colors["err"], "#dc2626", 106, None),
            ("🔄 Whitelist", rebuild_wl, self.colors["warn"], "#d97706", 116, "#1a1205"),
            ("🧹 Кеш", clear_cache, "#475569", "#334155", 92, None),
            ("🔍 Зависимости", check_deps, "#a855f7", "#9333ea", 132, None),
            ("📤 Экспорт", export_mods, "#334155", "#1e293b", 110, None),
        ]:
            kw = {"text_color": tc} if tc else {}
            ctk.CTkButton(bf, text=txt, command=cmd, fg_color=fg, hover_color=hv,
                          font=self.font_b, height=36, width=w, corner_radius=9,
                          **kw).pack(side="left", padx=3)
        win.bind("<Escape>", lambda e: win.destroy())

    # ---------- редактор новостей ----------
    def _open_news_editor(self, parent):
        win = ctk.CTkToplevel(parent)
        win.title("Редактор новостей"); win.geometry("720x660"); win.minsize(620, 540)
        win.configure(fg_color=self.colors["bg"]); win.transient(parent)
        ctk.CTkLabel(win, text="📰 Новости канала", font=self.font_logo,
                     text_color=self.colors["text"]).pack(anchor="w", padx=20, pady=(16, 4))
        ctk.CTkLabel(win, text="Правки сохраняются локально и в news_export.json для publish.py",
                     font=self.font_s, text_color=self.colors["dim"]).pack(anchor="w", padx=20)
        lst = ctk.CTkScrollableFrame(win, fg_color=self.colors["panel"], corner_radius=14,
                                     border_width=1, border_color=self.colors["border"],
                                     scrollbar_button_color=self.colors["border"],
                                     scrollbar_button_hover_color=self.accent)
        lst.pack(fill="both", expand=True, padx=20, pady=12)
        form = ctk.CTkFrame(win, fg_color=self.colors["panel"], corner_radius=14,
                            border_width=1, border_color=self.colors["border"])
        form.pack(fill="x", padx=20, pady=(0, 16))
        fi = ctk.CTkFrame(form, fg_color="transparent"); fi.pack(fill="x", padx=16, pady=12)
        t_var, d_var, i_var = ctk.StringVar(), ctk.StringVar(), ctk.StringVar(value="⚡")
        hot_var = ctk.BooleanVar(value=False)
        r1 = ctk.CTkFrame(fi, fg_color="transparent"); r1.pack(fill="x", pady=3)
        ctk.CTkEntry(r1, textvariable=i_var, width=52, height=32, font=self.font_t,
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=8).pack(side="left")
        ctk.CTkEntry(r1, textvariable=t_var, height=32, font=self.font_t, placeholder_text="Заголовок",
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=8).pack(side="left", fill="x", expand=True, padx=8)
        ctk.CTkCheckBox(r1, text="hot", variable=hot_var, font=self.font_s, width=64).pack(side="left")
        r2 = ctk.CTkFrame(fi, fg_color="transparent"); r2.pack(fill="x", pady=3)
        ctk.CTkEntry(r2, textvariable=d_var, height=32, font=self.font_t, placeholder_text="Описание",
                     fg_color=self.colors["card"], border_color=self.colors["border"],
                     corner_radius=8).pack(side="left", fill="x", expand=True)

        def redraw():
            for w in lst.winfo_children():
                w.destroy()
            if not self.news_list:
                ctk.CTkLabel(lst, text="Новостей нет", font=self.font_t,
                             text_color=self.colors["dim"]).pack(pady=20)
                return
            for idx, n in enumerate(self.news_list):
                row = ctk.CTkFrame(lst, fg_color=self.colors["card"], corner_radius=10)
                row.pack(fill="x", pady=3, padx=4)
                ctk.CTkFrame(row, fg_color=self.accent if n.get("hot") else self.colors["dim2"],
                             width=3, height=1, corner_radius=2).pack(side="left", fill="y",
                                                                      padx=(7, 10), pady=8)
                tx = ctk.CTkFrame(row, fg_color="transparent")
                tx.pack(side="left", fill="x", expand=True, pady=8)
                ctk.CTkLabel(tx, text=f"{n.get('date','')}  {n.get('icon','')} {n.get('title','')}",
                             font=self.font_b, text_color=self.colors["text"], anchor="w").pack(fill="x")
                ctk.CTkLabel(tx, text=n.get("desc", ""), font=self.font_s,
                             text_color=self.colors["dim"], anchor="w",
                             wraplength=420, justify="left").pack(fill="x")
                btns = ctk.CTkFrame(row, fg_color="transparent"); btns.pack(side="right", padx=8)

                def toggle(i=idx):
                    self.news_list[i]["hot"] = not self.news_list[i].get("hot")
                    save_news(self.news_list); redraw(); self._rebuild_news()

                def up(i=idx):
                    if i > 0:
                        self.news_list[i - 1], self.news_list[i] = self.news_list[i], self.news_list[i - 1]
                        save_news(self.news_list); redraw(); self._rebuild_news()

                def rm(i=idx):
                    if self._confirm("Удалить новость", self.news_list[i].get("title", ""), win):
                        self.news_list.pop(i)
                        save_news(self.news_list); redraw(); self._rebuild_news()
                ctk.CTkButton(btns, text="★", width=32, height=28, fg_color=self.colors["card_hi"],
                              hover_color=self.accent, corner_radius=7, command=toggle).pack(side="left", padx=2)
                ctk.CTkButton(btns, text="↑", width=32, height=28, fg_color=self.colors["card_hi"],
                              hover_color=self.accent, corner_radius=7, command=up).pack(side="left", padx=2)
                ctk.CTkButton(btns, text="✕", width=32, height=28, fg_color=self.colors["err"],
                              hover_color="#dc2626", corner_radius=7, command=rm).pack(side="left", padx=2)

        def add():
            t = t_var.get().strip()
            if not t:
                self._msg("Пусто", "Введите заголовок.", "warning", win); return
            today = datetime.now().strftime("%d %b %Y")
            for a, b in {"Jan": "янв", "Feb": "фев", "Mar": "мар", "Apr": "апр", "May": "мая",
                         "Jun": "июн", "Jul": "июл", "Aug": "авг", "Sep": "сен", "Oct": "окт",
                         "Nov": "ноя", "Dec": "дек"}.items():
                today = today.replace(a, b)
            self.news_list.insert(0, {"date": today, "icon": i_var.get().strip() or "📰",
                                      "title": t, "desc": d_var.get().strip(),
                                      "hot": bool(hot_var.get())})
            self.news_list = self.news_list[:8]
            save_news(self.news_list)
            t_var.set(""); d_var.set(""); hot_var.set(False)
            redraw(); self._rebuild_news()
            self._set_status("📰 Новость добавлена локально", "success")

        def export():
            save_news(self.news_list)
            self._msg("Экспорт", f"Файл готов:\n{P.news_export}\n\n"
                      f"Скопируйте его рядом с publish.py как news.json и запустите публикацию.",
                      "success", win)
        ctk.CTkButton(r2, text="➕ Добавить", width=116, height=32, fg_color=self.colors["ok"],
                      hover_color="#16a34a", corner_radius=9, font=self.font_b,
                      command=add).pack(side="left", padx=(8, 0))
        ctk.CTkButton(r2, text="📤 Экспорт", width=104, height=32, fg_color=self.colors["card"],
                      hover_color=self.colors["card_hi"], corner_radius=9, font=self.font_b,
                      command=export).pack(side="left", padx=6)
        redraw()
        win.bind("<Escape>", lambda e: win.destroy())

    def _on_close(self):
        if self.is_launching:
            self._msg("Занято", "Дождитесь завершения установки или игры.", "warning"); return
        if not self._confirm("Выход", f"Сохранить настройки и закрыть {LAUNCHER_NAME}?", self):
            return
        cfg = load_config()
        cfg.update({"nickname": self.nickname_var.get(), "ram": str(self.ram_var.get()),
                    "java_path": self.java_var.get(), "graphics_preset": self.quality_var.get()})
        save_config(cfg)
        if self.rpc:
            try:
                self.rpc.clear(); self.rpc.close()
            except Exception:
                pass
        hide_mods()
        self.destroy()


if __name__ == "__main__":
    if sys.version_info < (3, 8):
        print("Требуется Python 3.8+")
        sys.exit(1)
    if "--reset-admin" in sys.argv:
        P.ensure()
        new = "".join(secrets.choice("abcdefghijkmnpqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789")
                      for _ in range(12))
        admin_set(new)
        print(f"Новый пароль администратора: {new}")
        print(f"Ключ восстановления:        {recovery_key()}")
        print(f"Конфиг: {P.config}")
        sys.exit(0)
    if "--show-recovery" in sys.argv:
        P.ensure()
        print(f"Ключ восстановления: {recovery_key()}")
        print(f"Конфиг: {P.config}")
        sys.exit(0)
    logger.info(f"🚀 {LAUNCHER_NAME} v{LAUNCHER_VERSION}")
    try:
        JLauncher(open_admin="--admin" in sys.argv).mainloop()
    except KeyboardInterrupt:
        sys.exit(0)
    except Exception as e:
        logger.critical(f"💥 Fatal: {e}", exc_info=True)