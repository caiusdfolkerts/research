/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Vector.Basic
public import matrix_mortality.tag_queue
public import matrix_mortality.undecidability.tracks
public import matrix_mortality.word_morphism

@[expose] public section

/-!
# Exact finite tag executions

This file turns a list of fixed-width strokes into a concrete tag execution.  It also builds the
canonical stroke history that consumes a prescribed number of complete blocks from a word.  The
construction is the low-level bridge between Neary's fixed-stride tracks and tag-system dynamics.
-/

namespace MatrixMortality.Undecidability

/-- Every lawful tag step has a complete deletion block at its source. -/
theorem tagStep_width_le {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (step : TagStep β output before after) :
    β ≤ before.length := by
  obtain ⟨stroke, rest, before_eq, _⟩ := step
  rw [before_eq, List.length_append, Stroke.length_letters]
  exact Nat.le_add_right β rest.length

/-- In a deterministic tag system, halting at a step source implies halting at its successor. -/
theorem tagHaltsFrom_after_step {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (step : TagStep β output before after)
    (halts : TagHaltsFrom β output before) :
    TagHaltsFrom β output after := by
  cases halts with
  | stop short => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) short)
  | step actual next_halts =>
      rw [tagStep_deterministic actual step] at next_halts
      exact next_halts

/-- A tag queue halts after exactly the indexed number of transitions. -/
def TagHaltsIn {α : Type*} (β : Nat) (output : α → List α) :
    Nat → List α → Prop
  | 0, queue => queue.length < β
  | steps + 1, queue =>
      ∃ next, TagStep β output queue next ∧ TagHaltsIn β output steps next

/-- Following one deterministic transition removes the first step of an indexed derivation. -/
theorem tagHaltsIn_after_step {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α} (step : TagStep β output before after)
    (halts : TagHaltsIn β output (steps + 1) before) :
    TagHaltsIn β output steps after := by
  obtain ⟨next, actual, next_halts⟩ := halts
  rw [tagStep_deterministic actual step] at next_halts
  exact next_halts

/-- A nonempty deterministic execution strictly lowers an indexed halting time. -/
theorem tagHaltsIn_after_transGen {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α}
    (reach : Relation.TransGen (TagStep β output) before after)
    (halts : TagHaltsIn β output steps before) :
    ∃ laterSteps, laterSteps < steps ∧ TagHaltsIn β output laterSteps after := by
  induction reach generalizing steps with
  | single step =>
      cases steps with
      | zero => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) halts)
      | succ steps => exact ⟨steps, Nat.lt_succ_self _, tagHaltsIn_after_step step halts⟩
  | @tail middle after _reach step ih =>
      obtain ⟨middleSteps, middle_lt, middle_halts⟩ := ih halts
      cases middleSteps with
      | zero => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) middle_halts)
      | succ middleSteps =>
          exact ⟨middleSteps, (Nat.lt_succ_self _).trans middle_lt,
            tagHaltsIn_after_step step middle_halts⟩

/-- The indexed and inductive definitions of finite tag halting coincide. -/
theorem tagHaltsFrom_iff_exists_tagHaltsIn {α : Type*} {β : Nat}
    {output : α → List α} {queue : List α} :
    TagHaltsFrom β output queue ↔ ∃ steps, TagHaltsIn β output steps queue := by
  constructor
  · intro halts
    induction halts with
    | stop short => exact ⟨0, short⟩
    | step transition _ ih =>
        obtain ⟨steps, later⟩ := ih
        exact ⟨steps + 1, ⟨_, transition, later⟩⟩
  · rintro ⟨steps, halts⟩
    induction steps generalizing queue with
    | zero => exact .stop halts
    | succ steps ih =>
        obtain ⟨next, transition, later⟩ := halts
        exact .step transition (ih later)

/-- A perpetually progressing predicate excludes finite tag halting. -/
theorem not_tagHaltsFrom_of_transGen_progress {α : Type*} {β : Nat}
    {output : α → List α} (invariant : List α → Prop)
    (progress : ∀ {queue}, invariant queue →
      ∃ next, invariant next ∧ Relation.TransGen (TagStep β output) queue next)
    {queue : List α} (holds : invariant queue) :
    ¬TagHaltsFrom β output queue := by
  rw [tagHaltsFrom_iff_exists_tagHaltsIn]
  rintro ⟨steps, halts⟩
  induction steps using Nat.strongRecOn generalizing queue with
  | ind steps ih =>
      obtain ⟨next, next_holds, reach⟩ := progress holds
      obtain ⟨laterSteps, later_lt, later_halts⟩ :=
        tagHaltsIn_after_transGen reach halts
      exact ih laterSteps later_lt next_holds later_halts

/-- A finite deterministic tag execution preserves and reflects eventual halting. -/
theorem tagHaltsFrom_after_reaches {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches β output before after)
    (halts : TagHaltsFrom β output before) :
    TagHaltsFrom β output after := by
  induction reach with
  | refl => exact halts
  | tail _ step ih => exact tagHaltsFrom_after_step step ih

/-- A stroke history takes exactly one transition per stroke. -/
theorem tagReachesIn_history {α : Type*} {β : Nat} (output : α → List α)
    (history : List (Stroke α β)) (tail : List α) :
    TagReachesIn β output history.length
      (consumed history ++ tail) (tail ++ produced output history) := by
  induction history generalizing tail with
  | nil => simpa using (Relation.ReachesIn.refl tail :
      TagReachesIn β output 0 tail tail)
  | cons stroke history ih =>
      apply Relation.ReachesIn.head
      · refine ⟨stroke, consumed history ++ tail, ?_, rfl⟩
        simp [List.append_assoc]
      · simpa only [produced_cons, List.append_assoc] using
          ih (tail ++ output stroke.head)

/-- A stroke history consumes its letters before touching the protected tail. -/
theorem tagReaches_history {α : Type*} {β : Nat} (output : α → List α)
    (history : List (Stroke α β)) (tail : List α) :
    TagReaches β output (consumed history ++ tail) (tail ++ produced output history) :=
  (tagReachesIn_history output history tail).toReaches

/-- A nonempty stroke history gives a nonempty tag execution. -/
theorem tagTransGen_history {α : Type*} {β : Nat} (output : α → List α)
    (stroke : Stroke α β) (history : List (Stroke α β)) (tail : List α) :
    Relation.TransGen (TagStep β output)
      (consumed (stroke :: history) ++ tail)
      (tail ++ produced output (stroke :: history)) :=
  (tagReachesIn_history output (stroke :: history) tail).toTransGen (by simp)

/-- The first `width` symbols of a sufficiently long word, with their exact length retained. -/
def frontVector {α : Type*} (width : Nat) (word : List α) (fits : width ≤ word.length) :
    List.Vector α width :=
  ⟨word.take width, by simp [Nat.min_eq_left fits]⟩

/-- Regard a nonempty fixed-length vector as one tag stroke. -/
def vectorStroke {α : Type*} {width : Nat} (width_pos : 0 < width)
    (block : List.Vector α width) : Stroke α width where
  head := block.toList.head (by
    intro empty
    have lengths := congrArg List.length empty
    rw [block.toList_length] at lengths
    simp at lengths
    omega)
  wake := block.toList.tail
  width := by
    rw [List.length_tail, block.toList_length]
    omega

@[simp]
theorem vectorStroke_letters {α : Type*} {width : Nat} (width_pos : 0 < width)
    (block : List.Vector α width) :
    (vectorStroke width_pos block).letters = block.toList := by
  obtain ⟨list, length_eq⟩ := block
  cases list with
  | nil => simp at length_eq; omega
  | cons _ _ => rfl

/-- Canonical strokes consuming `count` complete blocks from the front of `word`. -/
def chunkHistory {α : Type*} (width : Nat) (width_pos : 0 < width) :
    (count : Nat) → (word : List α) → count * width ≤ word.length → List (Stroke α width)
  | 0, _, _ => []
  | count + 1, word, enough =>
      let frontFits : width ≤ word.length := by
        have : width ≤ (count + 1) * width := by
          rw [Nat.succ_mul]
          omega
        exact this.trans enough
      vectorStroke width_pos (frontVector width word frontFits) ::
        chunkHistory width width_pos count (word.drop width) (by
          rw [Nat.succ_mul] at enough
          rw [List.length_drop]
          omega)

@[simp]
theorem chunkHistory_length {α : Type*} (width : Nat) (width_pos : 0 < width)
    (count : Nat) (word : List α) (enough : count * width ≤ word.length) :
    (chunkHistory width width_pos count word enough).length = count := by
  induction count generalizing word with
  | zero => simp only [chunkHistory, List.length_nil]
  | succ count ih =>
      simp only [chunkHistory, List.length_cons]
      rw [ih]

/-- Canonical block strokes consume exactly the corresponding prefix. -/
theorem consumed_chunkHistory {α : Type*} (width : Nat) (width_pos : 0 < width)
    (count : Nat) (word : List α) (enough : count * width ≤ word.length) :
    consumed (chunkHistory width width_pos count word enough) = word.take (count * width) := by
  induction count generalizing word with
  | zero => simp only [chunkHistory, consumed_nil, Nat.zero_mul, List.take_zero]
  | succ count ih =>
      simp only [chunkHistory, consumed_cons]
      rw [vectorStroke_letters]
      simp only [frontVector, List.Vector.toList_mk]
      rw [ih]
      rw [show (count + 1) * width = width + count * width by
        simp [Nat.add_mul, Nat.add_comm]]
      rw [← List.take_append_drop width (word.take (width + count * width))]
      simp only [List.take_take, List.drop_take]
      congr 1
      · rw [Nat.min_eq_left (by omega)]
      · congr 1
        omega

/-- Heads at successive multiples of `width` in a protected prefix. -/
def sampleHeads {α : Type*} (width : Nat) (width_pos : 0 < width) (count : Nat)
    (word : List α) (enough : count * width ≤ word.length) : List α :=
  List.ofFn fun index : Fin count =>
    word.get ⟨index.val * width,
      ((Nat.mul_lt_mul_right width_pos).mpr index.isLt).trans_le enough⟩

@[simp]
theorem sampleHeads_length {α : Type*} (width : Nat) (width_pos : 0 < width)
    (count : Nat) (word : List α) (enough : count * width ≤ word.length) :
    (sampleHeads width width_pos count word enough).length = count := by
  simp [sampleHeads]

theorem vectorStroke_frontVector_head {α : Type*} (width : Nat) (width_pos : 0 < width)
    (word : List α) (fits : width ≤ word.length) :
    (vectorStroke width_pos (frontVector width word fits)).head =
      word.get ⟨0, width_pos.trans_le fits⟩ := by
  obtain ⟨width, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt width_pos)
  cases word with
  | nil => simp at fits
  | cons head tail => simp [vectorStroke, frontVector]

/-- The deterministic step from any queue containing a complete deletion block. -/
theorem tagStep_one {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (word : List α) (enough : width ≤ word.length) :
    TagStep width output word
      (word.drop width ++ output (word.get ⟨0, width_pos.trans_le enough⟩)) := by
  refine ⟨vectorStroke width_pos (frontVector width word enough), word.drop width, ?_, ?_⟩
  · rw [vectorStroke_letters]
    exact (List.take_append_drop width word).symm
  · rw [vectorStroke_frontVector_head]

/-- Execute one deterministic step from any queue containing a complete deletion block. -/
theorem tagReaches_one {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (word : List α) (enough : width ≤ word.length) :
    TagReaches width output word
      (word.drop width ++ output (word.get ⟨0, width_pos.trans_le enough⟩)) :=
  Relation.ReflTransGen.single (tagStep_one width width_pos output word enough)

/-- A finite execution followed by a terminating execution already terminates at its source. -/
theorem tagHaltsFrom_of_reaches {α : Type*} {width : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches width output before after)
    (halts : TagHaltsFrom width output after) :
    TagHaltsFrom width output before := by
  induction reach with
  | refl => exact halts
  | tail _ step ih => exact ih (.step step halts)

theorem tagHaltsFrom_iff_of_reaches {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches β output before after) :
    TagHaltsFrom β output before ↔ TagHaltsFrom β output after :=
  ⟨tagHaltsFrom_after_reaches reach, tagHaltsFrom_of_reaches reach⟩

/-- Every letter at an index divisible by `stride` equals `letter`. -/
def ConstantAtMultiples {α : Type*} (stride : Nat) (letter : α) (word : List α) : Prop :=
  ∀ (index : Nat) (index_lt : index < word.length), stride ∣ index →
    word[index] = letter

theorem ConstantAtMultiples.replicate {α : Type*} (stride count : Nat) (letter : α) :
    ConstantAtMultiples stride letter (List.replicate count letter) := by
  intro index index_lt _
  exact List.getElem_replicate index_lt

theorem ConstantAtMultiples.append {α : Type*} {stride : Nat} {letter : α}
    {left right : List α} (left_clean : ConstantAtMultiples stride letter left)
    (right_clean : ConstantAtMultiples stride letter right)
    (left_aligned : stride ∣ left.length) :
    ConstantAtMultiples stride letter (left ++ right) := by
  intro index index_lt index_aligned
  by_cases in_left : index < left.length
  · rw [List.getElem_append_left in_left]
    exact left_clean index in_left index_aligned
  · have left_le : left.length ≤ index := Nat.le_of_not_gt in_left
    have right_lt : index - left.length < right.length := by
      simp only [List.length_append] at index_lt
      omega
    rw [List.getElem_append_right (Nat.le_of_not_gt in_left)]
    exact right_clean (index - left.length) right_lt
      (Nat.dvd_sub index_aligned left_aligned)

theorem ConstantAtMultiples.drop {α : Type*} {stride : Nat} {letter : α}
    {word : List α} (clean : ConstantAtMultiples stride letter word)
    (offset : Nat) (offset_aligned : stride ∣ offset) :
    ConstantAtMultiples stride letter (word.drop offset) := by
  intro index index_lt index_aligned
  rw [List.getElem_drop]
  have source_lt : offset + index < word.length := by
    simp only [List.length_drop] at index_lt
    omega
  exact clean (offset + index) source_lt (Nat.dvd_add offset_aligned index_aligned)

theorem ConstantAtMultiples.of_dvd {α : Type*} {small large : Nat} {letter : α}
    {word : List α} (clean : ConstantAtMultiples small letter word)
    (divides : small ∣ large) :
    ConstantAtMultiples large letter word := by
  intro index index_lt index_aligned
  exact clean index index_lt (Nat.dvd_trans divides index_aligned)

/-- A queue drains if every possible head is one letter that emits only itself. -/
theorem tagHaltsFrom_of_constantAtMultiples {α : Type*} (width : Nat)
    (width_large : 2 ≤ width) (output : α → List α) (letter : α)
    (letter_output : output letter = [letter]) (word : List α)
    (clean : ConstantAtMultiples width letter word) :
    TagHaltsFrom width output word := by
  let rec drain (queue : List α) (queue_clean : ConstantAtMultiples width letter queue) :
      TagHaltsFrom width output queue := by
      by_cases short : queue.length < width
      · exact .stop short
      · have width_pos : 0 < width := by omega
        have enough : width ≤ queue.length := Nat.le_of_not_gt short
        have head : queue.get ⟨0, width_pos.trans_le enough⟩ = letter :=
          queue_clean 0 (width_pos.trans_le enough) (Nat.dvd_zero width)
        let next := queue.drop width ++ [letter]
        have next_clean : ConstantAtMultiples width letter next := by
          intro index index_lt index_aligned
          by_cases in_drop : index < (queue.drop width).length
          · rw [List.getElem_append_left in_drop]
            rw [List.getElem_drop]
            have source_lt : width + index < queue.length := by
              simp only [List.length_drop] at in_drop
              omega
            exact queue_clean (width + index) source_lt
              (Nat.dvd_add (Nat.dvd_refl width) index_aligned)
          · have at_last : index = (queue.drop width).length := by
              simp only [next, List.length_append, List.length_cons, List.length_nil] at index_lt
              omega
            subst index
            simp [next]
        have reach := tagReaches_one width width_pos output queue enough
        rw [head, letter_output] at reach
        exact tagHaltsFrom_of_reaches reach (drain next next_clean)
    termination_by queue.length
    decreasing_by
      simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]
      omega
  exact drain word clean

/-- A unary queue drains whenever one step deletes at least two letters and emits one. -/
theorem tagHaltsFrom_replicate_fixed {α : Type*} (width : Nat) (width_large : 2 ≤ width)
    (output : α → List α) (letter : α) (letter_output : output letter = [letter])
    (count : Nat) :
    TagHaltsFrom width output (List.replicate count letter) := by
  exact tagHaltsFrom_of_constantAtMultiples width width_large output letter letter_output _
    (ConstantAtMultiples.replicate width count letter)

/-- The heads of the canonical strokes are precisely the fixed-stride samples. -/
theorem chunkHistory_heads {α : Type*} (width : Nat) (width_pos : 0 < width)
    (count : Nat) (word : List α) (enough : count * width ≤ word.length) :
    (chunkHistory width width_pos count word enough).map Stroke.head =
      sampleHeads width width_pos count word enough := by
  induction count generalizing word with
  | zero => simp [chunkHistory, sampleHeads]
  | succ count ih =>
      simp only [chunkHistory, List.map_cons, sampleHeads, List.ofFn_succ]
      rw [List.cons.injEq]
      constructor
      · simpa using vectorStroke_frontVector_head width width_pos word _
      · rw [ih]
        apply congrArg List.ofFn
        funext index
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [Nat.succ_mul, Nat.add_comm]

/-- Canonical chunk traversal takes exactly one transition per complete chunk. -/
theorem tagReachesIn_chunks {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (count : Nat) (word tail : List α)
    (enough : count * width ≤ word.length) :
    TagReachesIn width output count (word.take (count * width) ++ tail)
      (tail ++ spell output (sampleHeads width width_pos count word enough)) := by
  have execution := tagReachesIn_history output
    (chunkHistory width width_pos count word enough) tail
  rw [chunkHistory_length] at execution
  rw [consumed_chunkHistory] at execution
  have emitted : produced output (chunkHistory width width_pos count word enough) =
      spell output (sampleHeads width width_pos count word enough) := by
    unfold produced spell
    rw [← List.flatMap_map]
    rw [chunkHistory_heads]
  rw [emitted] at execution
  exact execution

/-- A complete protected prefix is consumed according to its fixed-stride heads. -/
theorem tagReaches_chunks {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (count : Nat) (word tail : List α)
    (enough : count * width ≤ word.length) :
    TagReaches width output (word.take (count * width) ++ tail)
      (tail ++ spell output (sampleHeads width width_pos count word enough)) :=
  (tagReachesIn_chunks width width_pos output count word tail enough).toReaches

/-- Consuming a positive number of complete chunks gives a nonempty execution. -/
theorem tagTransGen_chunks {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (count : Nat) (count_pos : 0 < count)
    (word tail : List α) (enough : count * width ≤ word.length) :
    Relation.TransGen (TagStep width output)
      (word.take (count * width) ++ tail)
      (tail ++ spell output (sampleHeads width width_pos count word enough)) :=
  (tagReachesIn_chunks width width_pos output count word tail enough).toTransGen count_pos

/-- Sampling a woven word after a phase offset recovers the corresponding prescribed track. -/
theorem sampleHeads_weave {α : Type*} {period columns : Nat} (period_pos : 0 < period)
    (columns_pos : 0 < columns) (grid : Fin period → Fin columns → α) (phase : Fin period)
    (tail : List α) (phase_fits : phase.val ≤ tail.length) :
    sampleHeads period period_pos columns
        ((weave period columns period_pos grid).drop phase.val ++ tail.take phase.val) (by
          rw [List.length_append, List.length_drop, weave_length, List.length_take,
            Nat.min_eq_left phase_fits]
          have phase_le : phase.val ≤ period * columns := by
            exact (Nat.le_of_lt phase.isLt).trans
              (Nat.le_mul_of_pos_right period columns_pos)
          rw [Nat.sub_add_cancel phase_le]
          simp [Nat.mul_comm]) =
      gridTrack grid phase := by
  unfold sampleHeads gridTrack
  apply congrArg List.ofFn
  funext column
  have sample_in_drop : column.val * period <
      ((weave period columns period_pos grid).drop phase.val).length := by
    rw [List.length_drop, weave_length]
    have next_column : (column.val + 1) * period ≤ columns * period :=
      Nat.mul_le_mul_right period (Nat.succ_le_of_lt column.isLt)
    have phase_before_next : column.val * period + phase.val < (column.val + 1) * period := by
      rw [Nat.succ_mul]
      omega
    rw [Nat.mul_comm period columns]
    omega
  rw [List.get_eq_getElem, List.getElem_append_left sample_in_drop]
  have source_index : phase.val + column.val * period <
      (weave period columns period_pos grid).length := by
    rw [weave_length, Nat.mul_comm period columns]
    have next_column : (column.val + 1) * period ≤ columns * period :=
      Nat.mul_le_mul_right period (Nat.succ_le_of_lt column.isLt)
    rw [Nat.succ_mul] at next_column
    omega
  rw [← List.getElem_drop' source_index]
  have prescribed := weave_get_track period_pos grid phase column
  rw [List.get_eq_getElem] at prescribed
  simpa [trackIndex, Nat.add_comm, Nat.mul_comm] using prescribed

/-- A contiguous range of columns on one woven track. -/
def gridTrackSlice {α : Type*} {period columns : Nat}
    (grid : Fin period → Fin columns → α) (phase : Fin period)
    (start count : Nat) (fits : start + count ≤ columns) : List α :=
  List.ofFn fun index : Fin count =>
    grid phase ⟨start + index, lt_of_lt_of_le (Nat.add_lt_add_left index.isLt start) fits⟩

@[simp]
theorem gridTrackSlice_length {α : Type*} {period columns : Nat}
    (grid : Fin period → Fin columns → α) (phase : Fin period)
    (start count : Nat) (fits : start + count ≤ columns) :
    (gridTrackSlice grid phase start count fits).length = count := by
  simp [gridTrackSlice]

theorem gridTrackSlice_zero {α : Type*} {period columns : Nat}
    (grid : Fin period → Fin columns → α) (phase : Fin period) (count : Nat)
    (fits : count ≤ columns) :
    gridTrackSlice grid phase 0 count (by simpa using fits) =
      (gridTrack grid phase).take count := by
  apply List.ext_getElem
  · simp [gridTrackSlice, gridTrack, Nat.min_eq_left fits]
  · intro index slice_bound track_bound
    rw [List.getElem_take]
    simp [gridTrackSlice, gridTrack]

theorem gridTrackSlice_suffix {α : Type*} {period columns : Nat}
    (grid : Fin period → Fin columns → α) (phase : Fin period) (start : Nat)
    (start_le : start ≤ columns) :
    gridTrackSlice grid phase start (columns - start)
        (Nat.le_of_eq (Nat.add_sub_of_le start_le)) =
      (gridTrack grid phase).drop start := by
  apply List.ext_getElem
  · simp [gridTrackSlice, gridTrack]
  · intro index slice_bound track_bound
    rw [List.getElem_drop]
    simp [gridTrackSlice, gridTrack]

/-- Sampling complete blocks after a column-aligned drop recovers that track slice. -/
theorem sampleHeads_weave_slice {α : Type*} {period columns : Nat} (period_pos : 0 < period)
    (grid : Fin period → Fin columns → α) (phase : Fin period) (start count : Nat)
    (fits : start + count ≤ columns) (tail : List α)
    (enough : count * period ≤
      ((weave period columns period_pos grid).drop (phase.val + period * start) ++ tail).length) :
    sampleHeads period period_pos count
        ((weave period columns period_pos grid).drop (phase.val + period * start) ++ tail)
        enough =
      gridTrackSlice grid phase start count fits := by
  unfold sampleHeads gridTrackSlice
  apply congrArg List.ofFn
  funext index
  let column : Fin columns :=
    ⟨start + index, lt_of_lt_of_le (Nat.add_lt_add_left index.isLt start) fits⟩
  have source_index_lt :
      phase.val + period * (start + index.val) < period * columns := by
    have column_lt : start + index.val < columns := column.isLt
    have before_next :
        phase.val + period * (start + index.val) < period * (start + index.val + 1) := by
      rw [Nat.mul_succ]
      omega
    exact before_next.trans_le <|
      Nat.mul_le_mul_left period (Nat.succ_le_of_lt column_lt)
  have sample_in_drop : index.val * period <
      ((weave period columns period_pos grid).drop (phase.val + period * start)).length := by
    rw [List.length_drop, weave_length]
    rw [Nat.lt_sub_iff_add_lt]
    convert source_index_lt using 1
    simp only [Nat.mul_add]; ac_rfl
  rw [List.get_eq_getElem, List.getElem_append_left sample_in_drop]
  have source_index : phase.val + period * start + index.val * period <
      (weave period columns period_pos grid).length := by
    rw [weave_length]
    convert source_index_lt using 1
    simp only [Nat.mul_add]; ac_rfl
  rw [← List.getElem_drop' source_index]
  have prescribed := weave_get_track period_pos grid phase column
  rw [List.get_eq_getElem] at prescribed
  simpa [trackIndex, column, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Nat.mul_add, Nat.mul_comm] using prescribed

/-- Rotate a track's repeated head padding through one deterministic terminal-letter step. -/
theorem tagReaches_rotate_terminal {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (letter : α) (track : List α)
    (track_long : width ≤ track.length)
    (prefix_eq : track.take (width - 1) = List.replicate (width - 1) letter)
    (terminal :
      track.getLast (List.ne_nil_of_length_pos (width_pos.trans_le track_long)) = letter)
    (letter_output : output letter = [letter]) :
    TagReaches width output
      ([letter] ++ spell output track.dropLast)
      (spell output (track.drop (width - 1))) := by
  let front := track.dropLast
  let middle := front.drop (width - 1)
  have front_length : front.length = track.length - 1 := List.length_dropLast
  have prefix_fits : width - 1 ≤ front.length := by
    rw [front_length]
    omega
  have front_prefix : front.take (width - 1) = List.replicate (width - 1) letter := by
    change track.dropLast.take (width - 1) = _
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left]
    · exact prefix_eq
    · omega
  have front_decomposition :
      front = List.replicate (width - 1) letter ++ middle := by
    rw [← front_prefix]
    exact (List.take_append_drop (width - 1) front).symm
  have track_decomposition : front ++ [letter] = track := by
    simpa [front, terminal] using
      List.dropLast_append_getLast
        (List.ne_nil_of_length_pos (width_pos.trans_le track_long))
  have source_shape :
      [letter] ++ spell output front =
        List.replicate width letter ++ spell output middle := by
    rw [front_decomposition, spell_append]
    have spell_replicate :
        spell output (List.replicate (width - 1) letter) =
          List.replicate (width - 1) letter := by
      induction width - 1 with
      | zero => rfl
      | succ count ih =>
          change List.flatMap output (List.replicate count letter) = _ at ih
          simp [List.replicate_succ, spell, letter_output, ih]
    rw [spell_replicate]
    have replicate_width :
        List.replicate width letter = letter :: List.replicate (width - 1) letter := by
      conv_lhs =>
        rw [show width = (width - 1) + 1 by omega]
        rw [List.replicate_succ]
    rw [replicate_width]
    simp
  have source_long : width ≤ ([letter] ++ spell output front).length := by
    rw [source_shape]
    simp
  have step := tagReaches_one width width_pos output
    ([letter] ++ spell output front) source_long
  have source_head :
      ([letter] ++ spell output front).get ⟨0, width_pos.trans_le source_long⟩ = letter := by
    simp
  rw [source_head, letter_output, source_shape] at step
  have target_shape :
      spell output (track.drop (width - 1)) = spell output middle ++ [letter] := by
    rw [← track_decomposition]
    rw [List.drop_append_of_le_length prefix_fits]
    rw [spell_append]
    simp [middle, spell, letter_output]
  rw [target_shape, source_shape]
  simpa using step

end MatrixMortality.Undecidability

