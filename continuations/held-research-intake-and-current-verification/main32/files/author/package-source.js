return function(H,load){
 const records=[];function add(path,role,rec,basis="current complete literal record"){
  if(!rec||typeof rec.text!=="string")throw Error("Whole source record missing: "+path);
  const p=H.pin(rec.text);if(!["git_blob","bytes","sha256"].every(k=>p[k]===rec.identity[k]))throw Error("Whole record identity mismatch: "+path);
  records.push({path,role,identity:rec.identity,text:rec.text,custody_basis:basis});
 }
 function key(path,role,k){add(path,role,load(k));}
 key("original/graph.json","complete immutable original commit graph","Main32:original:hosted:graph");
 key("original/net.json","complete fixed original net Merkle delta","Main32:original:hosted:net-intake");
 key("original/history-index.json","complete chronological transition index","Main32:source:history-index");
 key("original/body-index.json","selected original byte custody index","Main32:original:hosted:body-index");
 key("original/status-contexts.json","complete selected literal mathematical/status contexts","Main32:source:contexts");
 key("placement/routing.json","exact source path to mathematical subject route","Main32:source:routing");
 key("placement/text-correspondence.json","three canonical whole before/after text pairs","Main32:source:metadata-pairs");
 key("placement/operations.json","all 679 typed physical operations","Main32:source:operations");
 key("placement/overlay.json","all raw before/after trees and exact inverse","Main32:source:overlay");
 key("placement/accepted-base.json","genuine Main31 adoption and exact canonical preimages","Main32:source:binding");
 key("author/draft-qualification.json","complete retained draft qualification and observer correction","Main32:source:qualification");
 key("author/check-result.json","complete finite static author result","Main32:author:hosted:check-result");
 key("author/unknown-whole-publication.json","preserved unknown pre-reset whole-history publication","Main32:recovery:unknown-publication");
 key("author/initial-count-finding.json","preserved initial observer count finding","Main32:author:hosted:count-finding");
 for(const p of load("Main32:history:part-locators"))key("original/history/part-"+String(p.part_index).padStart(2,"0")+".json","complete chronological raw-tree transitions","Main32:history:hosted:part-"+p.part_index);
 for(const p of load("Main32:original:body-index").parts)records.push({path:"original/bodies/part-"+String(p.part_index).padStart(2,"0")+".json",role:"required complete original body carrier",identity:p.identity,text:null,custody_basis:"Complete whole-byte intake and whole publication/readback closed before runtime reset. Exact index recovered now; no repeated whole-payload pass claimed."});
 const authored_files=[];load("Main32:metadata").authored.forEach((r,i)=>{const record_path="authored/part-"+String(i).padStart(2,"0")+".txt";add(record_path,r.role,{identity:r.identity,text:r.text});authored_files.push({record_path,physical_path:r.path,role:r.role,identity:r.identity,mode:"100644"});});
 for(const [path,role,k]of [
 ["author/hash.js","exact retained UTF8/Git/SHA helper","review:hash-code"],
 ["author/git-reader.js","exact finite raw-tree reader and hash helper","Main32:author:git-reader-code"],
 ["author/io.js","immutable blob publication/readback helper","generator:io-code"],
 ["author/routing.js","exact subject routing builder","Main32:author:routing-code"],
 ["author/build-navigation.js","current qualified authored navigation builder","Main32:author:metadata-code"],
 ["author/build-operations.js","exact typed operation builder","Main32:author:operation-builder-code"],
 ["author/build-overlay.js","exact finite raw overlay builder","Main32:author:overlay-factory-code"],
 ["author/build-history-parts.js","distinct split history recovery builder","Main32:author:history-part-builder-code"],
 ["author/check-main32.js","complete finite source observer","Main32:author:checker-code"],
 ["author/input-assembler.js","exact checker input reconstruction","Main32:author:input-assembler-code"],
 ["author/package-source.js","complete record selection and packet serialization","Main32:author:package-code"]]){const text=load(k);add(path,role,{identity:H.pin(text),text},"Complete literal author code; inline packet readback authenticates its bytes.");}
 key("MANIFEST.json","current finite physical manifest","Main32:source:manifest");
 key("CONTRACT.json","current preservation and no-runtime contract","Main32:source:contract");
 key("RECIPE.json","exact Root materialization and review recipe","Main32:source:recipe");
 const seen=new Set();for(const r of records){if(seen.has(r.path))throw Error("Duplicate record path");seen.add(r.path);}
 const inline_records=[],required_external_records=[];
 for(const r of records){const d={path:r.path,role:r.role,identity:r.identity,encoding:"utf-8",custody_basis:r.custody_basis};if(r.text!==null&&r.identity.bytes<=160000)inline_records.push({...d,complete_utf8:r.text});else required_external_records.push({...d,required:true});}
 const manifest=load("Main32:manifest"),source={schema:"p196-main32-complete-finite-source-v1",author_task:"/root/prior_migration_review",scope:"Fixed PR514 original 8b756 to e768; exact archival subject placement only on adopted Main31 920d99f3.",manifest:load("Main32:source:manifest").identity,contract:load("Main32:source:contract").identity,recipe:load("Main32:source:recipe").identity,accepted_base:manifest.base,expected_tree:manifest.expected_tree,ordered_parents:manifest.ordered_parents,counts:manifest.counts,authored_files,inline_records,required_external_records,required_record_count:records.length,byte_custody:"All selected original bodies are in the six REQUIRED complete carriers. The pre-reset whole-body custody is reused explicitly; the current observer authenticates exact body-index/path joins and selected reread contexts.",status:"SOURCE_ONLY; independent current review, actual Main32 construction/adoption, final accounting, current Python tests and native acceptance remain separate.",historical_nulls:"The external accepted-base binding supplies the genuine Main31 adoption without rewriting earlier null proposal observations. Current actual_candidate fields still remain null for unmaterialized Main32.",retained_intermediate_draft_qualification:load("Main32:qualification:intermediate").identity,actual_candidate:null,actual_adoption:null,source_review:null,native_execution:0,original_actions_requests:0,ref_mutations:0};
 return{source,records};
};