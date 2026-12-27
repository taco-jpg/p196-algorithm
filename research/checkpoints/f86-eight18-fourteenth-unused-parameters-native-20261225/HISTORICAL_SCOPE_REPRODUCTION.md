# Historical code scope correction

The packet is disabled. Run only the pure DATA wrappers: first `node HISTORICAL_SCOPE_REPRODUCE_PREVIOUS.mjs PACKET OLD_REPORT.json`, then `python HISTORICAL_SCOPE_DATA_CHECKER.py PACKET CURRENT_REPORT.json`. Neither executes or imports any controller, restoration helper, compiler, checker or model. The old17462 report must reproduce in full. Current checks preserve all3390 old bodies, the exact current19-code guard, and the three historical17/18/18 maps.
