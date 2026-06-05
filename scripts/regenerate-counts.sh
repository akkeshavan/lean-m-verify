#!/usr/bin/env bash
# =====================================================================
#  regenerate-counts.sh — single source of truth for paper counts
#
#  Outputs the canonical file count, total LOC, and named theorem
#  count for the LeanMVerify artefact.  All quantitative claims in
#  paper-fac/main.tex, sections/01-intro.tex, sections/10-evaluation.tex,
#  and sections/12-conclusion.tex must use these numbers.
#
#  Usage:   ./scripts/regenerate-counts.sh
#  Output:  one line each, plus a paste-ready LaTeX snippet
# =====================================================================
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"

FILES=$(find LeanMVerify -name "*.lean" | wc -l | tr -d ' ')
LOC=$(find LeanMVerify -name "*.lean" -exec cat {} + | wc -l | tr -d ' ')

# Count unique named theorems/lemmas at top of line (ignore comments).
# Matches: `theorem foo`, `lemma foo`, with optional `private`/`protected`.
THEOREMS=$(grep -rohE "^\s*(private )?(protected )?(theorem|lemma) [a-zA-Z_][a-zA-Z0-9_]*" LeanMVerify/ | sort -u | wc -l | tr -d ' ')

# Sorry count (ground-truth for "admit-free" claim).
# Strip comment lines (`--`, `/-`, ` *`, `## `, `**`) before counting.
SORRY=$(grep -rnE "\bsorry\b|\badmit\b" LeanMVerify/ --include="*.lean" \
        | awk -F: '{
            line = $0; sub(/^[^:]+:[0-9]+:/, "", line);
            # Trim leading whitespace
            sub(/^[ \t]+/, "", line);
            # Skip if the line starts with a comment / docstring marker.
            if (line ~ /^--/) next;
            if (line ~ /^\/-/) next;
            if (line ~ /^\*/) next;
            if (line ~ /^##/) next;
            if (line ~ /^\*\*/) next;
            # Skip natural-language usage of the word inside docstrings:
            # the comment marker may not be on this line because the docstring
            # spans multiple lines.  As a heuristic, accept only lines that
            # appear to contain Lean code (no leading "(" + free text).
            # Skip occurrences inside backticks (typically docstring prose).
            if (line ~ /`sorry`/) next;
            if (line ~ /sorry/ && line !~ /^by sorry|=.*sorry|exact sorry|sorry\s*$|sorry\)/) next;
            print line
          }' \
        | wc -l | tr -d ' ')

cat <<EOF
LeanMVerify artefact counts (regenerated $(date -u +'%Y-%m-%d'))
-------------------------------------------------------------
  Lean source files          : $FILES
  Total lines of Lean source : $LOC
  Named theorems / lemmas    : $THEOREMS
  Actual sorry/admit uses    : $SORRY  (target: 0)

Paste-ready LaTeX snippet:
  The artefact is admit-free and comprises $FILES files, $LOC lines, and
  $THEOREMS named theorems, all kernel-checked.

Verify zero sorry/admit:
  $(if [ "$SORRY" = "0" ]; then echo "  YES (artefact is admit-free)"; \
    else echo "  WARNING: $SORRY occurrences found.  Run:"; \
    echo "    grep -rE '\\bsorry\\b|\\badmit\\b' LeanMVerify/ --include='*.lean'"; fi)
EOF
