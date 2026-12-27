# Independent sparse-checkout receiver review

PASS: 103 current source/workflow/data checks and 28 report-contract checks, with 10 substantive findings. The 168 earlier implementation checks are inherited by exact full-source equality and were not rerun.

Actual source: bddfb853c99b34a46ca4c5ed4858c3438cbeb2d8. Current receiver: 22,578 bytes, unchanged. Current workflow: 1,765 bytes, one reversible 281-byte sparse-directory insertion. The current prepared plan is unarmed. Its comparison with the old prepared template changes only the workflow digest; the immediate retired parent had a frozen activation plan, whose binding fields have been reset.

The complete saved failed run establishes cancellation in checkout and skipped Python steps. Original archive requests remain zero/UNREAD. This review does not establish a cause beyond that observation, successful checkout, Python syntax/runtime execution, portable object readiness, or native proof acceptance.

The exact official actions/checkout v4 source is embedded in the complete inputs. The new Root delta report is an actual ancestor through the sole intended parent e9644acc1b7efe37b2177a14a68ecc886dc1c88d. This report and all new files stay beneath the already selected independent-review sparse directory.

Run `node reproduce.mjs /path/to/this/directory` to reproduce the pure saved-text checks. It reads only this packet and executes neither the receiver nor any original, Python, Lean, native, or ref operation. The earlier single authorized ref assistance remains historical, durable and closed. Root owns any later activation and original receiving.
