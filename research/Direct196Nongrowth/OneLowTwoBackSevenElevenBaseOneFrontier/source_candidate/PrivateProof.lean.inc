private theorem later_stop_positive
    (i currentStop : Nat) (h : i+10≤currentStop) : 0<currentStop := by
  omega

private theorem original_before_later_stop
    (i currentStop : Nat) (h : i+10≤currentStop) : i<currentStop := by
  omega

private theorem prefix_start_before_later_stop
    (start i currentStop v : Nat)
    (hStart : start≤i) (hLater : i+10≤currentStop) (hCurrent : currentStop≤v) :
    start≤v := by
  omega

