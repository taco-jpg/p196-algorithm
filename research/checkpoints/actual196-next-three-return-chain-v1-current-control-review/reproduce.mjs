
/** Pure read-only reproduction over complete returned ordinary inputs and checker files. */
export function reproduce(payload) {
 const scripts=payload.scripts,hm={exports:{}};
 new Function("module",scripts["hash_runtime.js"])(hm);
 const names=["review_helpers.js","check_program_graph.js","check_current_api.js","check_cache_binding.js","check_restoration.js","check_report.js","run_review.cjs"];
 const run=new Function(names.map(n=>scripts[n]).join("\n")+";return runReview;")();
 return run(payload,hm.exports.H);
}
