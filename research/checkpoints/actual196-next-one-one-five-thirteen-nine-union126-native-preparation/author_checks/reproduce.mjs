import checker from "./check_source.cjs";
import helpers from "./runtime_helpers.cjs";
import hash from "./hash_runtime.cjs";
import builder from "../build_runtime.cjs";
import sourceChecker from "../check_current_source_inputs.cjs";

export function reproduce(manifest, completeInputTexts, supportTexts) {
  return checker.checkReturnChainAuthor(manifest, completeInputTexts, supportTexts, {
    H: hash.H,
    U: helpers,
    buildNextReturnChain: builder.buildNextReturnChain,
    checkReturnChainSourceInputs: sourceChecker.checkReturnChainSourceInputs
  });
}
