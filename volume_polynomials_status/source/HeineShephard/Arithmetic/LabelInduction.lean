module

public import HeineShephard.Arithmetic.Diagram

/-! Symmetry reduces the cubic table to the twenty possible multisets
of the four kinds of variables. -/

@[expose] public section
noncomputable section

namespace HeineShephard.Arithmetic.Label

theorem check_triples {σ τ : Type}
    (P : Label σ τ → Label σ τ → Label σ τ → Prop)
    (swap : ∀ {i j k}, P j i k → P i j k)
    (flip : ∀ {i j k}, P i k j → P i j k)
    (hBBB : ∀ i j k, P (.B i) (.B j) (.B k))
    (hBBC : ∀ i j k, P (.B i) (.B j) (.C k))
    (hBBS : ∀ i j k, P (.B i) (.B j) (.S k))
    (hBBI : ∀ i j, P (.B i) (.B j) .I)
    (hBCC : ∀ i j k, P (.B i) (.C j) (.C k))
    (hBCS : ∀ i j k, P (.B i) (.C j) (.S k))
    (hBCI : ∀ i j, P (.B i) (.C j) .I)
    (hBSS : ∀ i j k, P (.B i) (.S j) (.S k))
    (hBSI : ∀ i j, P (.B i) (.S j) .I)
    (hBII : ∀ i, P (.B i) .I .I)
    (hCCC : ∀ i j k, P (.C i) (.C j) (.C k))
    (hCCS : ∀ i j k, P (.C i) (.C j) (.S k))
    (hCCI : ∀ i j, P (.C i) (.C j) .I)
    (hCSS : ∀ i j k, P (.C i) (.S j) (.S k))
    (hCSI : ∀ i j, P (.C i) (.S j) .I)
    (hCII : ∀ i, P (.C i) .I .I)
    (hSSS : ∀ i j k, P (.S i) (.S j) (.S k))
    (hSSI : ∀ i j, P (.S i) (.S j) .I)
    (hSII : ∀ i, P (.S i) .I .I)
    (hIII : P .I .I .I)
    : ∀ i j k, P i j k
  | .B i, .B j, .B k => hBBB i j k
  | .B i, .B j, .C k => hBBC i j k
  | .B i, .B j, .S k => hBBS i j k
  | .B i, .B j, .I => hBBI i j
  | .B i, .C j, .B k => flip (hBBC i k j)
  | .B i, .C j, .C k => hBCC i j k
  | .B i, .C j, .S k => hBCS i j k
  | .B i, .C j, .I => hBCI i j
  | .B i, .S j, .B k => flip (hBBS i k j)
  | .B i, .S j, .C k => flip (hBCS i k j)
  | .B i, .S j, .S k => hBSS i j k
  | .B i, .S j, .I => hBSI i j
  | .B i, .I, .B k => flip (hBBI i k)
  | .B i, .I, .C k => flip (hBCI i k)
  | .B i, .I, .S k => flip (hBSI i k)
  | .B i, .I, .I => hBII i
  | .C i, .B j, .B k => swap (flip (hBBC j k i))
  | .C i, .B j, .C k => swap (hBCC j i k)
  | .C i, .B j, .S k => swap (hBCS j i k)
  | .C i, .B j, .I => swap (hBCI j i)
  | .C i, .C j, .B k => flip (swap (hBCC k i j))
  | .C i, .C j, .C k => hCCC i j k
  | .C i, .C j, .S k => hCCS i j k
  | .C i, .C j, .I => hCCI i j
  | .C i, .S j, .B k => flip (swap (hBCS k i j))
  | .C i, .S j, .C k => flip (hCCS i k j)
  | .C i, .S j, .S k => hCSS i j k
  | .C i, .S j, .I => hCSI i j
  | .C i, .I, .B k => flip (swap (hBCI k i))
  | .C i, .I, .C k => flip (hCCI i k)
  | .C i, .I, .S k => flip (hCSI i k)
  | .C i, .I, .I => hCII i
  | .S i, .B j, .B k => swap (flip (hBBS j k i))
  | .S i, .B j, .C k => swap (flip (hBCS j k i))
  | .S i, .B j, .S k => swap (hBSS j i k)
  | .S i, .B j, .I => swap (hBSI j i)
  | .S i, .C j, .B k => swap (flip (swap (hBCS k j i)))
  | .S i, .C j, .C k => swap (flip (hCCS j k i))
  | .S i, .C j, .S k => swap (hCSS j i k)
  | .S i, .C j, .I => swap (hCSI j i)
  | .S i, .S j, .B k => flip (swap (hBSS k i j))
  | .S i, .S j, .C k => flip (swap (hCSS k i j))
  | .S i, .S j, .S k => hSSS i j k
  | .S i, .S j, .I => hSSI i j
  | .S i, .I, .B k => flip (swap (hBSI k i))
  | .S i, .I, .C k => flip (swap (hCSI k i))
  | .S i, .I, .S k => flip (hSSI i k)
  | .S i, .I, .I => hSII i
  | .I, .B j, .B k => swap (flip (hBBI j k))
  | .I, .B j, .C k => swap (flip (hBCI j k))
  | .I, .B j, .S k => swap (flip (hBSI j k))
  | .I, .B j, .I => swap (hBII j)
  | .I, .C j, .B k => swap (flip (swap (hBCI k j)))
  | .I, .C j, .C k => swap (flip (hCCI j k))
  | .I, .C j, .S k => swap (flip (hCSI j k))
  | .I, .C j, .I => swap (hCII j)
  | .I, .S j, .B k => swap (flip (swap (hBSI k j)))
  | .I, .S j, .C k => swap (flip (swap (hCSI k j)))
  | .I, .S j, .S k => swap (flip (hSSI j k))
  | .I, .S j, .I => swap (hSII j)
  | .I, .I, .B k => flip (swap (hBII k))
  | .I, .I, .C k => flip (swap (hCII k))
  | .I, .I, .S k => flip (swap (hSII k))
  | .I, .I, .I => hIII

end HeineShephard.Arithmetic.Label
