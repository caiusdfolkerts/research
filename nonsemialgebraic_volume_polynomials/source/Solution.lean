module

public import nonsemialgebraic_volume_polynomials

@[expose] public section

open VolumePolynomials
namespace PalomarVolumePolynomials
theorem semialgebraicity_iff {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) ↔ n ≤ 2 := VolumePolynomials.Main.semialgebraicity_iff hn hd
theorem polytope_locus_not_semialgebraic {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ TauCeti.IsSemialgebraic (FullDimensionalPolytopeLocus n d) := VolumePolynomials.Main.polytope_locus_not_semialgebraic hn hd

end PalomarVolumePolynomials
