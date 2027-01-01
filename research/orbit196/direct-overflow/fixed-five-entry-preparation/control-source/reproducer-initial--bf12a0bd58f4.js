"use strict";
return function reproduceQueue5(indexArtifact,partArtifacts,H) {
  const index=JSON.parse(indexArtifact.body), bank={}, checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
  ck("complete-part-count",partArtifacts.length===index.parts.length);
  for(let i=0;i<index.parts.length;i++){
    const a=partArtifacts[i],p=index.parts[i];
    ck("part-whole-pin-"+(i+1),pinEq(H.pin(a.body),p.pin));
    const parsed=JSON.parse(a.body);
    ck("part-order-"+(i+1),parsed.part===i+1&&parsed.part_count===index.parts.length&&parsed.files.length===p.file_count);
    for(const row of parsed.files){
      ck("unique-whole-input-"+row.git_blob,!bank[row.git_blob]&&row.git_blob===row.pin.git_blob&&pinEq(H.pin(row.body),row.pin));
      bank[row.git_blob]=row;
    }
  }
  ck("complete-text-count",Object.keys(bank).length===index.unique_text_count);
  ck("complete-text-byte-count",Object.values(bank).reduce((n,x)=>n+x.pin.bytes,0)===index.raw_unique_text_bytes);
  function restore(x){
    if(Array.isArray(x))return x.map(restore);
    if(!x||typeof x!=="object")return x;
    if(Object.keys(x).length===1&&x.$text){
      if(!bank[x.$text])throw Error("Missing exact body "+x.$text);
      return bank[x.$text].body;
    }
    return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,restore(v)]));
  }
  const I=restore(index.structure);
  const author=new Function(I.programs.author_checker.body)()(I.author_inputs,H);
  ck("author-result-exact",JSON.stringify(author,null,2)+"\n"===I.expected.author_result.body);
  ck("author-1372-zero",author.check_count===1372&&author.failed===0);
  const inverse=new Function(I.programs.inverse_checker.body)()(I.inverse_inputs,H);
  ck("inverse-result-exact",JSON.stringify(inverse,null,2)+"\n"===I.expected.inverse_result.body);
  ck("inverse-363-zero",inverse.check_count===363&&inverse.failed===0);
  const built=new Function(I.programs.metadata_builder.body)()(I.metadata_inputs,H);
  for(const key of ["provider","selection","guard","config","input_map","hosted_plan","controller","workflow","transport_tests"]){
    ck("metadata-reproduces-selected-"+key,built[key].body===I.author_inputs.current[key].body&&pinEq(built[key].pin,I.author_inputs.current[key].pin));
  }
  const aliases={provider:"providerDraft",selection:"selectionDraft",guard:"guardDraft",config:"configDraft",input_map:"mapDraft",hosted_plan:"hostedDraft"};
  const makeDelta=new Function(I.programs.structured_delta_builder.body)();
  for(const [key,oldKey] of Object.entries(aliases)){
    const delta=makeDelta(I.metadata_inputs[oldKey],I.author_inputs.current[key],H);
    ck("whole-json-delta-exact-"+key,JSON.stringify(delta,null,2)+"\n"===I.metadata_deltas[key].body);
  }
  return {schema:"P196_QUEUE5_REPRODUCIBLE_AUTHOR_BUNDLE_RECEIPT_V1",status:"PASS_REPRODUCED_DISABLED_SOURCE_DATA_ONLY",
    input_index:indexArtifact.pin,part_count:index.parts.length,unique_text_count:index.unique_text_count,
    author_comparisons:author.check_count,inverse_comparisons:inverse.check_count,
    packaging_checks:checks.length,failed:checks.filter(x=>!x.pass).length,checks,
    qualification:"Reproduction repeats the recorded pure source/data checks; these are not extra independent reviews or Python/native tests.",
    python:"NOT_RUN_ALL_68_MANDATORY",native_calls:0,provider_replays:0,archive_requests:0,job_log_requests:0,
    execution_authorized:false};
};