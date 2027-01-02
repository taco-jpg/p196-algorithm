# Preventive exact tactic correction

Source-only, uncompiled. Original d2a8e70e remains intact. M193 identified the unsupported `by_contra` tactic from existing original runtime diagnostics. One command becomes `apply Classical.byContradiction` followed by `intro earlier`; complete types, every audit, pure certificate 和 remaining proof bytes are unchanged. No new native diagnostic is claimed. Author74/0 reproduces with the exact successor inputs. The ongoing M193 focused peer owns this correction check. Original196 remains OPEN.
