# Residually Finite Groups Without Residually Finite JNVN Quotients (MathOverflow 513767)

Unconditional, universe-polymorphic Lean 4 disproof of
[MathOverflow question 513767](https://mathoverflow.net/questions/513767) (*"Just
non-virtually-nilpotent quotients in residually finite groups"*, 2026; cross-posted at
[Math StackExchange 5144915](https://math.stackexchange.com/questions/5144915)), accompanied by a
standalone AMS LaTeX paper.

## Main Result

A group $Q$ is *virtually nilpotent* if it contains a finite-index nilpotent subgroup, and *just
non-virtually-nilpotent* (JNVN) if it is not virtually nilpotent while every proper quotient $Q / M$
($1 \neq M \trianglelefteq Q$) is virtually nilpotent. Every finitely generated non-virtually-nilpotent
group admits at least one JNVN quotient, and when $G$ is finitely generated solvable every JNVN
quotient is virtually metabelian and hence residually finite (Groves 1971; Breuillard 2007).

- **`Mathoverflow513767.mathoverflow_513767`**: In every universe `Type u`, it is **false** that
  every finitely generated, residually finite, non-virtually-nilpotent group $G$ admits a residually
  finite JNVN quotient. Following B. H. Neumann (1937), let
  $G = \langle t, s \rangle \le \prod_{k=0}^{\infty} \mathrm{Alt}(\mathbb{Z}/(2k+5)\mathbb{Z})$,
  where $t_k(x) = x + 1 \pmod{2k+5}$ and $s_k = (0, 1, 2)$. Then $G$ is $2$-generated, residually
  finite, and contains $K = \bigoplus_{k=0}^{\infty} \mathrm{Alt}(\mathbb{Z}/(2k+5)\mathbb{Z})$,
  with $G / K \cong \mathrm{Alt}_{\mathrm{fin}}(\mathbb{Z}) \rtimes \mathbb{Z}$; classifying every
  normal subgroup $N \trianglelefteq G$ shows that $G / K$ (which contains the infinite simple group
  $\mathrm{Alt}_{\mathrm{fin}}(\mathbb{Z})$ and is therefore not residually finite) is the unique
  JNVN quotient of $G$.

The theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom
axioms, `0` `decide`/`native_decide`, `0` `maxHeartbeats` overrides, 13 minimal Mathlib imports).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (34 lines, 3 Mathlib imports).
- `Solution.lean` — re-exports `Mathoverflow513767` for mechanical verification by `lake comparator`.
- `Mathoverflow513767.lean` — complete self-contained Lean 4 proof (2,154 lines).
- `paper/mathoverflow_513767.tex`, `paper/mathoverflow_513767.pdf` — standalone AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
