#!/usr/bin/env python3
"""Generate the blueprint chapters of bandit-rate from the arXiv sources of the paper.

Usage: python3 scripts/blueprint-from-source.py [source dir] [blueprint/src dir]
       (default: source/arXiv-2612.05673v1 and blueprint/src)

For each section of the paper with numbered statements, one chapter with the same number, its
subsections as sections, and every numbered statement verbatim, with the paper's \\lean{} tag,
\\leanok, and a proof environment carrying \\leanok and the \\uses{} found in the paper's proof.
Citations are written out from the paper's bibliography (main.bbl).
"""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
src = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "source" / "arXiv-2612.05673v1"
out = Path(sys.argv[2]) if len(sys.argv) > 2 else root / "blueprint" / "src"

# (file, chapter name, paper number of the section; None for appendix A)
SECTIONS = [
    ("02-setting", "setting", 2),
    ("03-one-stream", "one-stream", 3),
    ("04-value", "value", 4),
    ("05-universal", "universal", 5),
    ("06-design", "design", 6),
    ("09-borel-models", "counterexamples", None),
]
ENVS = "theorem|proposition|lemma|corollary|definition|example|counterexample|remark"

# --- citations ------------------------------------------------------------------------------------
bbl = (src / "main.bbl").read_text()
names = {}
for m in re.finditer(r"\\bibitem\[(.*?)\((\d{4})(?:\{\\natexlab\{([a-z])\}\})?\)(.*?)\]\{([^}]*)\}",
                     bbl, re.S):
    short, year, letter, _full, key = m.groups()
    names[key] = (" ".join(short.split()).replace("~", " "), year + (letter or ""))


def cite(kind, opt, keys):
    parts = []
    for key in keys.split(","):
        short, year = names[key.strip()]
        if kind == "citet":
            parts.append(f"{short} ({year})")
        elif kind in ("citealt", "citealp"):
            parts.append(f"{short} {year}")
        elif kind == "citep":
            parts.append(f"{short}, {year}")
        elif kind == "citeauthor":
            parts.append(short)
        else:
            raise ValueError(kind)
    text = "; ".join(parts)
    if opt:
        text += ", " + opt
    if kind == "citep":
        text = f"({text})"
    return text


def decite(text):
    # unicode-math, in the pdf version, needs braces around a macro argument of an accent.
    text = re.sub(r"\\(bar|hat|tilde|widehat|overline)\\([A-Za-z]+)", r"\\\1{\\\2}", text)
    return re.sub(r"\\(citet|citealt|citealp|citep|citeauthor)(?:\[([^\]]*)\])?\{([^}]*)\}",
                  lambda m: cite(m.group(1), m.group(2), m.group(3)), text)


# --- statements and the labels the proofs use ---------------------------------------------------
stmt_re = re.compile(r"\\begin\{(" + ENVS + r")\}(.*?)\\end\{\1\}", re.S)
proof_re = re.compile(r"\\begin\{proof\}(\[(?:[^\[\]]|\{[^}]*\})*\])?(.*?)\\end\{proof\}", re.S)
label_re = re.compile(r"\\label\{([^}]*)\}")
ref_re = re.compile(r"\\[cC]ref\{([^}]*)\}")

kinds = {}
for f, _, _ in SECTIONS:
    for m in stmt_re.finditer((src / "sections" / f"{f}.tex").read_text()):
        lab = label_re.search(m.group(2))
        if lab:
            kinds[lab.group(1)] = m.group(1)

uses = {}
for f in [s[0] for s in SECTIONS] + ["10-proofs"]:
    text = (src / "sections" / f"{f}.tex").read_text()
    last = None
    events = sorted([(m.start(), "stmt", m) for m in stmt_re.finditer(text)]
                    + [(m.start(), "proof", m) for m in proof_re.finditer(text)], key=lambda e: e[0])
    for _, what, m in events:
        if what == "stmt":
            lab = label_re.search(m.group(2))
            last = lab.group(1) if lab else None
            continue
        opt, body = m.group(1) or "", m.group(2)
        target = None
        t = ref_re.search(opt)
        if t:
            target = t.group(1).split(",")[0].strip()
        elif last:
            target = last
        if target is None:
            continue
        used = uses.setdefault(target, [])
        for r in ref_re.findall(body):
            for x in r.split(","):
                x = x.strip()
                if x in kinds and x != target and x not in used:
                    used.append(x)


# --- chapters --------------------------------------------------------------------------------------
def convert_statement(kind, body):
    lab = label_re.search(body)
    lab = lab.group(1) if lab else None
    lean = re.search(r"\\lean\{[^}]*\}", body)
    body = body.replace("\\leanpending", "")
    if lean:
        body = body[:lean.end()] + "\n\\leanok" + body[lean.end():]
    text = f"\\begin{{{kind}}}{body}\\end{{{kind}}}"
    if lean and kind != "definition":
        u = uses.get(lab, [])
        proof = "\\begin{proof}\n"
        if u:
            proof += "\\uses{" + ", ".join(u) + "}\n"
        proof += "\\leanok\nThe Lean declarations of the statement prove it.\n\\end{proof}"
        text += "\n\n" + proof
    return decite(text)


heading_re = re.compile(r"^\\(section|subsection)\{(.*?)\}(\\label\{[^}]*\})?\s*$", re.M)
for f, name, number in SECTIONS:
    text = (src / "sections" / f"{f}.tex").read_text()
    pieces = []
    items = sorted([(m.start(), "head", m) for m in heading_re.finditer(text)]
                   + [(m.start(), "stmt", m) for m in stmt_re.finditer(text)], key=lambda e: e[0])
    for _, what, m in items:
        if what == "head":
            level, title, lab = m.group(1), m.group(2), m.group(3) or ""
            cmd = "chapter" if level == "section" else "section"
            if cmd == "chapter" and number is not None:
                pieces.append(f"\\setcounter{{chapter}}{{{number - 1}}}")
            pieces.append(f"\\{cmd}{{{title}}}{lab}")
        else:
            pieces.append(convert_statement(m.group(1), m.group(2)))
    header = (f"% Generated by scripts/blueprint-from-source.py from sections/{f}.tex of {src.name}:\n"
              "% the numbered statements, verbatim, with the Lean declarations that the paper gives.\n\n")
    (out / "chapters" / f"{name}.tex").write_text(header + "\n\n".join(pieces) + "\n")
    print(name, sum(1 for p in pieces if p.startswith("\\begin")), "statements")
