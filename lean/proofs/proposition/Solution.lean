-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589StripData (horizontal between)
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589Strip (a result)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardin229589TailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Hardin229589Row q k) (rs : List (Hardin229589Row q k)) :
    hardin229589TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [hardin229589TailDefects, DefectTransfer.tailDefects,
        hardin229589BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardin229589Defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Hardin229589Row q k)) :
    hardin229589Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [hardin229589Defects, DefectTransfer.defects, hardin229589BondDefects,
        DefectTransfer.bondDefects, hardin229589TailDefects_eq]

private theorem hardin229589Count_eq_a (n : ℕ) : hardin229589Count n = a n := by
  unfold hardin229589Count a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229589Defects_eq, hardin229589Within, horizontal,
    hardin229589Between, between, hardin229589Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardin229589Count_eq_a] using result t
