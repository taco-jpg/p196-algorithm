function reproduceIndependentFourGate(currentFiles, reviewFiles) {
 "use strict";
 const parse=p=>JSON.parse(reviewFiles[p]);
 const base=new Function(reviewFiles["INDEPENDENT_HASH_HELPERS.js"]+";return {pins,canon,treeFromFiles,gitTreeHash};")();
 const memo=new Map(),H={...base,pins:s=>{if(!memo.has(s))memo.set(s,base.pins(s));return memo.get(s);}};
 const binding=parse("INDEPENDENT_BINDINGS.json"),rows=[];
 for(const part of binding.current_row_parts){
  const text=reviewFiles[part.file],pin=H.pins(text);
  if(pin.bytes!==part.bytes||pin.sha256!==part.sha256||pin.git_blob_sha1!==part.git_blob_sha1)throw Error("Current row carrier differs");
  const values=JSON.parse(text).rows;
  if(rows.length!==part.start||values.length!==part.count)throw Error("Current row carrier order differs");
  rows.push(...values);
 }
 const authorRecipe=JSON.parse(currentFiles["CURRENT_DATA_INPUT_RECIPE.json"]);
 const authorFiles=Object.fromEntries(authorRecipe.whole_text_paths.map(p=>[p,currentFiles[p]]));
 const authorFn=new Function("return "+currentFiles["CURRENT_DATA_CHECKER.js"])();
 const author=authorFn({files:authorFiles,rows},s=>({...H.pins(s),mode:"100644"}));
 const expectedAuthor=JSON.parse(currentFiles["CURRENT_DATA_CHECKS.json"]);
 const evidence={
  config:binding.candidate,rows,current_commit:parse("git/CurrentCommit.json"),
  current_tree:parse("git/CurrentPacket.json"),spines:parse("git/AuthenticatedPathSpines.json"),
  parent_tree:parse("git/EarlyParentPacket.json"),baseline_tree:parse("git/Original47Packet.json"),
  repair_tree:parse("git/RepairReviewPacket.json"),admission_tree:parse("git/SevenAdmissionPacket.json"),
  selected_tree:parse("git/SevenSelectedPacket.json"),
  reads:binding.current_whole_reads,external_reads:binding.fresh_external_whole_reads,
  binary:binding.saved_binary,author:{actual:author,exact:H.canon(author)===H.canon(expectedAuthor)}
 };
 const fn=new Function(reviewFiles["INDEPENDENT_DATA_CHECKER.js"]+";return verifyIndependentFourGate;")();
 const actual=fn(currentFiles,evidence,H),manifest=parse("INDEPENDENT_DATA_CHECKS.json"),expectedChecks=[];
 for(const part of manifest.records){
  const text=reviewFiles[part.file],pin=H.pins(text);
  if(pin.bytes!==part.bytes||pin.sha256!==part.sha256||pin.git_blob_sha1!==part.git_blob_sha1)throw Error("Independent check carrier differs");
  const values=JSON.parse(text).checks;
  if(expectedChecks.length!==part.start||values.length!==part.count)throw Error("Independent check carrier order differs");
  expectedChecks.push(...values);
 }
 const expected={...manifest.report_fields,checks:expectedChecks},canonical=H.canon(expected)+"\n";
 if(H.pins(canonical).sha256!==manifest.complete_canonical_report.sha256)throw Error("Complete independent report identity differs");
 return {actual,exact_independent_report:H.canon(actual)===H.canon(expected),exact_author_report:H.canon(author)===H.canon(expectedAuthor)};
}
