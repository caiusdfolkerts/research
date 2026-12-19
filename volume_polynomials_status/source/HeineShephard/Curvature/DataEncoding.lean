module

public import HeineShephard.Effective.RepresentedSearch

/-!
# Uniform enumeration and total search for rational tables

The code spaces are the primitive-recursive ones from the coefficient
programs. They admit total enumeration, with an arbitrary default for
ill-formed natural-number codes. Search uses a proof of termination
provided independently for each application.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented

variable {α β : Type} [Representation α] [Representation β]

instance listCode : Inhabited (Code (List β)) := ⟨([] : List (Code β))⟩

def enumerate (β : Type) [Representation β] [Inhabited (Code β)] (n : ℕ) : β :=
  decode ((Encodable.decode (α := Code β) n).getD default)

theorem enumerate_surjective (β : Type) [Representation β] [Inhabited (Code β)] :
    Function.Surjective (enumerate β) := by
  intro b
  obtain ⟨c, rfl⟩ := Representation.onto b
  exact ⟨Encodable.encode c, by simp [enumerate]⟩

theorem primitive_enumerate (β : Type) [Representation β] [Inhabited (Code β)] :
    Primitive (enumerate β) :=
  ⟨fun n => (Encodable.decode (α := Code β) n).getD default,
    Primrec.option_getD_default.comp Primrec.decode, fun _ => rfl⟩

variable [Inhabited (Code β)] (P : α × β → Prop) [DecidablePred P]
    (hP : ∀ a, ∃ b, P (a,b))

omit [Representation α] [DecidablePred P] in
include hP in
theorem exists_index (a : α) : ∃ n : ℕ, P (a, enumerate β n) := by
  obtain ⟨b, hb⟩ := hP a
  obtain ⟨n, rfl⟩ := enumerate_surjective β b
  exact ⟨n, hb⟩

def search (a : α) : β :=
  enumerate β (Nat.find (exists_index P hP a))

omit [Representation α] in
theorem search_spec (a : α) : P (a, search P hP a) :=
  Nat.find_spec (exists_index P hP a)

theorem effective_search (hp : EffectivePred P) : Effective (search P hP) := by
  have hh : EffectivePred (fun x : α × ℕ => P (x.1, enumerate β x.2)) :=
    hp.comp (Effective.fst.pair ((primitive_enumerate β).effective.comp Effective.snd))
  exact (primitive_enumerate β).effective.comp (Effective.find hh (exists_index P hP))

end HeineShephard.Curvature.Data
