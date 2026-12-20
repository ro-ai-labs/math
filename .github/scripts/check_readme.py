"""Keep the front-page inventory and local links in sync with this checkout."""

import argparse
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
README = ROOT / "README.md"
BEGIN = "<!-- begin manuscript inventory -->"
END = "<!-- end manuscript inventory -->"


def inventory(papers):
    groups = []
    total = 0
    for paper in papers:
        count = len(list((paper / "companions").glob("*.tex")))
        if count:
            total += count
            path = paper.relative_to(ROOT).as_posix()
            groups.append(f"[{paper.name[:2]} ({count})]({path}/companions/)")
    return (
        f"{BEGIN}\n**{len(papers)} numbered papers** · **{total} companion manuscripts**\n\n"
        "Companions by paper — " + " · ".join(groups) + f"\n{END}"
    )


def check(readme, papers):
    errors = []
    numbers = set()
    for paper in papers:
        number = paper.name[:2]
        if number in numbers:
            errors.append(f"Duplicate paper number {number}")
        numbers.add(number)
        prefix = f"| **{number}** |"
        rows = [line for line in readme.splitlines() if line.startswith(prefix)]
        guide = paper.relative_to(ROOT).as_posix() + "/README.md"
        if len(rows) != 1 or f"]({guide})" not in rows[0]:
            errors.append(f"Expected one manuscript row for {number} linking to {guide}")

    for number in re.findall(r"^\| \*\*(\d\d)\*\* \|", readme, re.M):
        if number not in numbers:
            errors.append(f"No paper directory for row {number}")

    # The front page uses inline Markdown links with simple path destinations.
    for target in re.findall(r"\]\(([^)\s]+)\)", readme):
        url = urlsplit(target)
        if not url.scheme and not url.netloc and url.path:
            if not (ROOT / unquote(url.path)).exists():
                errors.append(f"Missing target {target}")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh just the inventory")
    args = parser.parse_args()
    papers = sorted((p for p in (ROOT / "preprints").glob("*/[0-9][0-9]-*")
                     if p.is_dir()), key=lambda p: p.name)
    readme = README.read_text(encoding="utf-8")
    if not papers or readme.count(BEGIN) != 1 or readme.count(END) != 1:
        raise SystemExit("Missing papers or ambiguous README inventory markers")
    before, _, rest = readme.partition(BEGIN)
    _, marker, after = rest.partition(END)
    if not marker:
        raise SystemExit("Reversed README inventory markers")
    updated = before + inventory(papers) + after
    errors = check(readme, papers)
    if updated != readme:
        if args.write:
            README.write_text(updated, encoding="utf-8")
        else:
            errors.append("Refresh the counts with python3 .github/scripts/check_readme.py --write")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"README inventory, {len(papers)} paper rows and local links verified")


if __name__ == "__main__":
    main()
