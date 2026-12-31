# Reproduce joint H4/H6 audit

Read and fully authenticate every UTF-8 input in checks/INPUTS.json. Build I with those keys; M is that manifest. Run Function("I","M",checker)(I,M) with checks/check_resolved_h.js. JSON.stringify(report,null,2)+"\n" must match checks/REPORT.json exactly:1266/1266. This is source DATA comparison, not Lean or an elaborating parser. All358 full assertions and requested axiom queries remain; no actual axiom output is supplied. The32 mathematical/scope topics remain separately qualified.
