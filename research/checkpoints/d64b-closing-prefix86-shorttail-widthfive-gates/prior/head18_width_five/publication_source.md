# Checked original First228 head18 roots: physical width at least five

At each independent original root `Q (76*k.val)`, a root beginning with18 有 physical width at least5. The arbitrary remaining tail is retained. The same thin module exposes the existing seven-edge exclusion of width4 at every original lap root.

这 is a composition of the already checked head18 width-four bridge 和 published global width-four exclusion. No finite transition, prefix probe, or original search was repeated. The remaining head18 second coefficients16 和18 are unresolved; no complete head18 exclusion or P196 resolution is claimed.

## Exact completed verification

- Source commit `512a09daa7ec7a40f14c756455ea0cf610a77487`; canonical run/job `51636911250` / `159609763380`.
- Canonical compilation, fresh official replay 和 both axiom audits: PASS. One selected new module, one fresh accepted replay key,143 source identities including142 baseline dependencies.
- Actual read-only ZIP validation: commit `a544cd2cdf913ac41b817cf7298e05c79e81fc89`, run/job `51640558522` / `159621902079`, validator exit0.
- Exact gate `bd2a79ca2830405dac0ffcdd2c5e051ac0390938`, SHA256 `2a67b4cbfc712b31d0f782218f0c876755466484d55f3d45a7bd41bf34eec6db`.
- Actual execution `e8e171c3014afb714f5c028ed43f95df7603d9da`, SHA256 `4190801a99014565d00333f36c7a26acb9c301aa06dff3820e0ffb292ce0b251`.
- Independent actual-outcome review `6aecc3b6d96b61a40758dea1d5602a5f5ae3acab`, SHA256 `5dbb77532eb19418aea12f1f39acf90dbf6a268fb5b9815369679715cf63e2e0`.
- Frozen manifest `f821494ae54d264d2e33ca8384e3d342d9d5d032`, SHA256 `75ad5b350bd55e767b64de6e60b6eacb3db2f4ff7c540767746a5995361f5a28`.

The executed validator inspected the actual original ZIP remotely. The independent review matched fresh delivery metadata, exact emitted gate/execution, all143 source identities, the selected source/trace/object identity/replay key 和 both audits. It did not repeat ZIP extraction, compilation, replay, or an original query. The thin archive contains one raw selected source;142 baseline source bodies remain exact-checkout evidence. Remote object identities are retained; local object bytes are not claimed.

## Complete new source

`lean/P196/N228ClosingHead18/MinimumWidthFive.lean`

Git blob `239712fbe6dfe8d498d3fce7aa3da29cd272e8ef`; SHA256 `87d93a21827d3f740517912cce5fa70a4d73996fc88dd89d72589867d0928988`.

```lean
import P196.N228ClosingHead18.MinimumWidthFour
import P196.N76WidthFourExclusion.WidthFourExclusion

namespace N228ClosingHead18
open MovingWall N76CycleLift N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Reuse the published seven-edge exclusion at each actual independent lap.
No finite case or transition computation is repeated. -/
theorem first228_root_width_ne_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    (Q (76*k.val)).length ≠ 4 := by
  intro hw
  have hl := (literal_first228_iff_original Q).mpr h
  apply N76Construction.WidthFour.width_four_seven_steps_impossible
    (fun i => Q (76*k.val+i)) (by simpa only [Nat.add_zero] using hw)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have ht' : 76*k.val+i+1<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  have ha :
      N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
        (tableFrame i) (Q (76*k.val+i)) (Q (76*k.val+(i+1))) := by
    simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he
  exact (table_accept_iff_original i (by omega) _ _).mp ha

/-- The head18 width-four interface and the already checked global width-four
exclusion supply a fifth physical cell. This is only a composition. -/
theorem first228_head18_width_at_least_five (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) : 5≤(Q (76*k.val)).length := by
  have h4 := first228_head18_width_at_least_four Q h k T hroot
  have hn := first228_root_width_ne_four Q h k
  omega

#print axioms first228_root_width_ne_four
#print axioms first228_head18_width_at_least_five
end N228ClosingHead18
```

## Exact registry

`lean/registry.d/N228ClosingHead18WidthFive.json`

Git blob `11f46a46cac551b607e037d1cd1c4e8842260633`; SHA256 `0507fbbe7886f5005f8605532a99084713da08f3beb75dcce88a3db1228e24a0`.

```json
{
  "N228ClosingHead18WidthFive": {
    "id": "N228ClosingHead18WidthFive",
    "title": "Original head18 roots have at least five physical cells",
    "scope": "At each independently indexed original First228 root, the published original seven-edge theorem excludes physical width four. The checked head18 lower bound four then implies physical width at least five. Only a composition; no finite case/transition rerun or complete head18 exclusion.",
    "roots": [
      "P196.N228ClosingHead18.MinimumWidthFive"
    ],
    "modules": [
      "P196.N228ClosingHead18.MinimumWidthFive"
    ],
    "endpoints": [
      "N228ClosingHead18.first228_root_width_ne_four",
      "N228ClosingHead18.first228_head18_width_at_least_five"
    ],
    "endpoint_modules": {
      "N228ClosingHead18.first228_root_width_ne_four": "P196.N228ClosingHead18.MinimumWidthFive",
      "N228ClosingHead18.first228_head18_width_at_least_five": "P196.N228ClosingHead18.MinimumWidthFive"
    }
  }
}
```
