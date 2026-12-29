# N1122 recorded-stop controller successor

Selected controller: CONTROLLER.R1.py. Selected plan: PLAN.R1.json. Both reside in the existing isolated recovery1 root. The previous CONTROLLER.py and PLAN.json are preserved unchanged.

The successor shares ATTEMPT_STARTED.json, RESULT.json, output paths, the one-attempt limit, and all prospective bounds. It creates no new allowance. The original51795 observation remains ABANDONED_UNOBSERVED_NO_ACCEPTANCE with unknown actual cost and process state.

SIGINT/SIGTERM handlers record a stop without raising. Recorded and pending requests are checked immediately before Popen, at every bounded supervision iteration, after cleanup, and at result gates. Existing group cleanup and resource checks remain literal. Terminal accounting is masked; handlers and the previous mask are restored afterward.

The focused author comparison passed102 checks and15 isolated mocked AST paths. It did not import or run the controller, create native processes, send real signals, probe processes, or repeat author105 or independent HOLD46. The terminal stop gate observes requests before durable terminal publication; all native stages have completed and cleanup has been reconciled at that gate. This is not a containment guarantee for SIGKILL or machine loss.

No new native attempt is authorized by this packet. Exact independent control review, a fresh old-outcome prelaunch observation, and genuine365/Root final activation are still required. The unchanged source and full5/full12 audit remain selected.
