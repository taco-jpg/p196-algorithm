return function reproduce(files) {
  const H = new Function(files["hash_helper.js"])();
  const controller = new Function(files["controller_review.js"])()(JSON.parse(files["inputs/controller.json"]), H);
  const metadata = new Function(files["metadata_review.js"])()(JSON.parse(files["inputs/metadata.json"]), H);
  const trees = new Function(files["tree_review.js"])()(JSON.parse(files["inputs/git_trees.json"]), H);
  const results = {controller, metadata, git_trees: trees};
  return {
    status: Object.values(results).every(x => x.failed === 0) ? "PASS_SOURCE_METADATA_REVIEW" : "FAIL",
    passed: Object.values(results).reduce((n, x) => n + x.passed, 0),
    failed: Object.values(results).reduce((n, x) => n + x.failed, 0),
    results,
    qualification: "Pure JavaScript source/metadata reproduction only. No Python, Git fetch, archive, accepted provider proof, native execution or ref mutation."
  };
};
