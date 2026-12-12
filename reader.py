"""Create a self-contained browser view of the output of the Lean parser."""
from pathlib import Path
import base64
import gzip
import json
import subprocess
import sys

names = """Genesis|Exodus|Leviticus|Numbers|Deuteronomy|Joshua|Judges|Ruth|1 Samuel|2 Samuel|1 Kings|2 Kings|1 Chronicles|2 Chronicles|Ezra|Nehemiah|Esther|Job|Psalms|Proverbs|Ecclesiastes|Song of Songs|Isaiah|Jeremiah|Lamentations|Ezekiel|Daniel|Hosea|Joel|Amos|Obadiah|Jonah|Micah|Nahum|Habakkuk|Zephaniah|Haggai|Zechariah|Malachi|Matthew|Mark|Luke|John|Acts|Romans|1 Corinthians|2 Corinthians|Galatians|Ephesians|Philippians|Colossians|1 Thessalonians|2 Thessalonians|1 Timothy|2 Timothy|Titus|Philemon|Hebrews|James|1 Peter|2 Peter|1 John|2 John|3 John|Jude|Revelation""".split("|")
data = Path("Data/engwebp.txt").read_text(encoding="utf8").splitlines()
parsed = subprocess.check_output(["lake","env","lean","--run","Export.lean"]).decode().splitlines()
if len(parsed) != len(data) or len(data) != 31103:
    raise ValueError("Incomplete export")
books = {}
for line, row in zip(data, parsed):
    code, cv, body = line.split(" ", 2)
    label, kind, logic = row.split("\t")
    if label != code + " " + cv:
        raise ValueError(label)
    c, v = map(int, cv.split(":"))
    chs = books.setdefault(code, [])
    if len(chs) < c:
        chs.append([])
    if v != len(chs[c-1])+1:
        raise ValueError(cv)
    chs[c-1].append([body,kind,logic])
if len(books) != len(names):
    raise ValueError("Missing book")
raw = json.dumps([dict(zip(books,names)),books],ensure_ascii=False,separators=(",",":")).encode()
packed = base64.b64encode(gzip.compress(raw, mtime=0)).decode()
template = Path("reader.template.html").read_text(encoding="utf8")
out = Path("Reader.html")
if "--check" in sys.argv:
    start, end = template.split("%%DATA%%")
    saved = out.read_text(encoding="utf8")
    if not saved.startswith(start) or not saved.endswith(end):
        raise ValueError("Reader template changed")
    if gzip.decompress(base64.b64decode(saved[len(start):-len(end)])) != raw:
        raise ValueError("Stale reader data")
    print(f"Verified {len(data)} formulas and reader entries")
else:
    out.write_text(template.replace("%%DATA%%",packed), encoding="utf8")
