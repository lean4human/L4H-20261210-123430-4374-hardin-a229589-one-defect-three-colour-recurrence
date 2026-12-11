-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589Strip

private theorem hardin229589_count_matches (n : ℕ) :
    hardin229589Count n =
      D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589Strip.a n := by
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simp only [hardin229589_count_matches]
  exact D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229589Strip.result t
