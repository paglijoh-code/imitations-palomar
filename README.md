# Sequences that imitate the Kolakoski sequence

This is a Lean 4 proof of the four theorems, except for one sentence of Theorem A, of a paper about words that share properties with the Kolakoski sequence
`K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …`, the sequence over `{1, 2}` that begins with 1 and is its own sequence of run
lengths.

**Nothing is proved here about the letter frequencies or the factors of `K` itself.** Whether its letters have
frequencies, and whether every factor allowed by the run-length rule occurs in it, are open questions. The four words show
that certain properties of `K` do not suffice to answer them.

Write `P(x)` for the sum of the first `x` letters of a word and `M(x) = P(x)/x` for their mean. The children of site `x`
are the sites `P(x), …, P(x+1) - 1`. The column of a cut `x` is the list of the residues of `x, P(x), P(P(x)), …` modulo a
fixed number `q`. A self-reader is a word that equals the list of the lengths of its maximal runs.

## What is proved

`Challenge.lean` states 11 theorems. `Solution.lean` proves them. All names are in the namespace `Imitations`.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `existsUnique_isKolakoski` | There is exactly one Kolakoski sequence. | Section 1, well known |
| `move_bijective` | Every letter move is a permutation of the strings of `h` digits. | Section 2, (2.1) |
| `column_succ` | Crossing a letter moves the column of a cut by the move of that letter. | Section 2 |
| `transitive_of_cyclic` | A cyclic order that contains two consecutive integers has transitive moves at every depth. | Lemma 1 |
| `theoremA` | A cube-free binary word with exact rows at almost all heights whose mean keeps falling. | Theorem A, without the sentence on factor complexity |
| `existsUnique_ruleB` | There is exactly one word with the cyclic run colours 3, 4, 2, 1, starting with 3. | Theorem B |
| `theoremB` | It is a self-reader with transitive moves and omits the allowed factor 21134. | Theorem B |
| `theoremC` | For every target `T` with slopes in [13.8, 15.2] there is a self-reader on 9, 12, 31 with `P(x) = T(x) + O(1)` and distinct columns. | Theorem C, first part |
| `theoremC_means` | Such a word, for a suitable target, has vanishing changes of the mean and the limit points [14, 15]. | Theorem C, second part |
| `existsUnique_ruleD` | There is exactly one word that starts with 2 and follows the rule of Theorem D. | Theorem D |
| `theoremD` | It is a self-reader with transitive moves, a missing allowed factor, recurring equal columns and no marked square. | Theorem D |

**What is not proved.**

- The sentence in Theorem A that the word can have polynomial factor complexity.
- In Section 1, formula (1.1) for the change of the mean, the equivalence of the two descriptions of smooth words, and the
  remark that a witness for an allowed factor needs freedom only at the last step.
- In Section 2, the remark that inverses are positive powers at finite depth, and the statements about the groups `L_s`,
  including (2.2). Only the bijectivity of the moves and the step from one cut to the next are stated as theorems.
- Section 6: the table of the properties that survive in each word, the complexity arguments, and the remarks on the
  scope of the examples.
- The remarks in Section 3 around Theorem D that are not part of the theorem, such as that in the small bands no finite
  stretch of surrounding letters determines the parity of a cut, and that the mean of the word of Theorem D falls
  infinitely often.
- The paper's own finite checks in the appendix: the pair check over 20 blocks and the join check with 51,240 cases. The
  Lean proof of Theorem A does not use them. It needs only ten blocks and one join. The lemmas of Section 5 are therefore
  not proved in the form in which the paper states them.

## The source

Johnny Paglino, *Sequences that imitate the Kolakoski sequence and what they rule out*, December 2026, unpublished. The
numbers here are those of the paper. No result is assumed.

## Differences from the paper

- Theorem A has a shorter proof. The low factor begins at a fixed place of the block code and ends in one fixed way, so
  only one join is checked. The residues modulo 420 are repaired in the high piece before it, by exchanging one block for
  another whose sum is smaller by one. The paper's middle and end pieces are not used.
- In Theorem A the fall of the mean and the proportion of sites with incorrect children are stated with positive
  constants given by existence. The proof gives 1/1000 for both.
- In the proof of Theorem C the marks that distinguish the cuts are at the heights `(2u+1)·2^m`, not `(2u+1)·m²`. Runs are
  counted from 0, and the first nine are written out. The hypothesis `T(0) = 0` is not needed.
- Lemma 1 is proved without the hypothesis that the letters are distinct and positive.

## Files

| File in `Imitations/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Sections 1 to 3 |
| `Words.lean` | Words over `Bool` and their run expansion |  |
| `Sequence.lean` | The Kolakoski sequence and its runs | Section 1 |
| `Moves.lean` | Letter moves, transitivity, Lemma 1 | Section 2 |
| `SelfReading.lean` | Words with a colour rule, their columns | Section 2 |
| `CyclicColours.lean` | The word with colours 3, 4, 2, 1 | Theorem B |
| `Tree.lean` | The moves of Theorem D are transitive | Section 3 |
| `Bands.lean` | The bands of the word of Theorem D | Section 3 |
| `MarkedSquares.lean` | Separation of marked copies, the missing factor | Theorem D |
| `Selection.lean` | The choice of the letters for a target | Section 4 |
| `Drift.lean` | The word that follows a target | Theorem C, first part |
| `Means.lean` | Vanishing changes and limit points | Theorem C, second part |
| `Ternary.lean` | A square-free word on three letters | Section 5 |
| `Stable.lean` | Words that stay cube-free under expansion | Section 5 |
| `CodeData.lean` | The ten blocks and their finite checks | Section 5, appendix |
| `Code.lean` | The block code | Section 5 |
| `Cubes.lean` | No cube at the joins, isolated 2s | Section 5 |
| `Extend.lean` | Rows, growth and a new join | Section 5 |
| `HighPiece.lean` | The high pieces | Section 5 |
| `Join.lean` | The join after the low factor | Section 5 |
| `Spelling.lean` | A high piece after a splice | Section 5 |
| `WrongParents.lean` | Counting the sites with incorrect children | Section 5 |
| `Stage.lean` | One stage of the construction | Section 5 |
| `Start.lean` | The start with a prefix of the Kolakoski sequence | Section 5 |
| `Density.lean` | Uniform density zero of the inexact rows | Section 5 |
| `Binary.lean` | The word of Theorem A | Theorem A |
| `Main.lean` | The theorems about the public definitions |  |

All finite checks are evaluated by Lean's kernel. The checks in `CodeData.lean` take several minutes.

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The results were discovered with AI research tools, directed by the author. The text of the paper and the Lean
files were written mainly by AI tools. **No person has checked the proof line by line, and there has been no peer
review.**

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The 11 `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
