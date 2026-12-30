return function(H, previousRaw, rootNRaw) {
"use strict";
function need(ok,message){if(!ok)throw Error(message);}
function json(value){return JSON.stringify(value,null,2)+"\n";}
const prior=JSON.parse(previousRaw),R={};
need(H.pin(previousRaw).git_blob==="a34d57cc60829468fe7ae8c5315d876a9b31c378","EXACT_PREDECESSOR");
need(H.pin(rootNRaw).git_blob==="d5faf9ed17a5112c30a469a98e77de16ff94c303","GENUINE_N_ADOPTION");
for(const r of prior.records){const p=H.pin(r.complete_utf8);need(!R[r.role]&&p.git_blob===r.identity.git_blob&&p.bytes===r.identity.bytes&&p.sha256===r.identity.sha256,"PRIOR_RECORD");R[r.role]=r.complete_utf8;}
const N=JSON.parse(rootNRaw);
need(N.head.commit==="332c6b3bf03e7abc263ce035c833d826a9c28042"&&N.head.tree==="59bcad4272161dda842d21b1e0b1a3e2f0969d54"&&N.derived_regular_files===56437&&N.decision==="ACCEPT_PHYSICAL_COMPONENT_WITHOUT_NATIVE_OR_MAIN_ACCEPTANCE","N_BASIS");
const outputs={},pairs=[];
function leaf(role,changes){const before=R[role];need(typeof before==="string","PRIOR_LEAF");let after=before;const spans=[];
for(const change of changes){const offset_utf16=after.indexOf(change.before);need(offset_utf16>=0&&after.indexOf(change.before,offset_utf16+1)<0,"EXACT_UNIQUE_SPAN "+role);after=after.slice(0,offset_utf16)+change.after+after.slice(offset_utf16+change.before.length);spans.push({offset_utf16,before:change.before,after:change.after});}
let inverse=after;for(const span of [...spans].reverse()){need(inverse.slice(span.offset_utf16,span.offset_utf16+span.after.length)===span.after,"INVERSE_SPAN");inverse=inverse.slice(0,span.offset_utf16)+span.before+inverse.slice(span.offset_utf16+span.after.length);}
need(inverse===before,"WHOLE_INVERSE");outputs[role]={raw:after,identity:H.pin(after)};pairs.push({role,coordinates:"sequential UTF16 offsets",before:{raw:before,identity:H.pin(before)},after:outputs[role],spans});}
const C=JSON.parse(R["controller/constants.json"]), priorActual=json(C.candidate_actual).trimEnd();
leaf("controller/constants.json",[
{before:'"commit": "e3ce8bc1049267af93af06f58bd5b19b24052571"',after:'"commit": null'},
{before:'"tree": "23ba485a7ef844776364b6a49ed00c589b7f28cc"',after:'"tree": "59bcad4272161dda842d21b1e0b1a3e2f0969d54"'},
{before:'"expected_tracked_files": 55772',after:'"expected_tracked_files": 56437'},
{before:'  "candidate_actual": {\n    "bytes": 48953,\n    "sha256": "66ec73950a53bcc468afac4b1b2c924c289b669e49289c5ff876d3767cf58e82",\n    "git_blob": "1b0cb8faae982b663716b9758855ef7bc7d8f257"\n  },',after:'  "candidate_actual": null,'}
]);
leaf("controller/root-execution.template.json",[
{before:'"commit": "e3ce8bc1049267af93af06f58bd5b19b24052571"',after:'"commit": null'},
{before:'"tree": "23ba485a7ef844776364b6a49ed00c589b7f28cc"',after:'"tree": "59bcad4272161dda842d21b1e0b1a3e2f0969d54"'},
{before:'"expected_tracked_files": 55772',after:'"expected_tracked_files": 56437'}
]);
leaf("author/render.js",[{before:'if(enabled){\n root=JSON.parse(rootDecisionRaw);',after:'if(enabled){\n  need(typeof C.candidate.commit==="string"&&/^[0-9a-f]{40}$/.test(C.candidate.commit)&&C.candidate.commit!=="0".repeat(40)&&validPin(C.candidate_actual),"VERIFICATION_CANDIDATE_UNBOUND");\n  root=JSON.parse(rootDecisionRaw);'}]);
leaf("evidence/current-candidate.json",[{before:R["evidence/current-candidate.json"],after:rootNRaw}]);
leaf("README.md",[{before:R["README.md"],after:
"# Current N-tree generation input\n\n"+
"This inert SOURCE selects adopted Main51N tree 59bcad4272161dda842d21b1e0b1a3e2f0969d54 and 56,437 tracked paths. The verification-only commit stays null until complete provider observations establish a successful reference publication, the exact same N tree, and a sole parent that was the observed published main head. Root's N adoption remains complete and literal. Its historical qualifications are preserved.\n\n"+
"The four bundled files, bootstrap, all twelve owned Python case bodies, all thirteen generation commands, and every process/publication limit remain byte-identical to a34d57. The renderer adds only a fail-closed candidate-binding prerequisite before its existing genuine Root execution binding. No new runtime mechanism is introduced.\n\n"+
"First invoke author/bind_candidate.js with the complete inert SOURCE and a complete p196.hosted-generation.N.candidate-publication-input.v1 record. It returns a reviewable candidate-bound SOURCE, INDEX and complete correspondence, with Root execution, ownership, dates, main-before and activation still null. Root must then review that exact candidate-bound SOURCE and separately supply its fresh execution document to the existing renderer. A candidate publication is not an execution grant.\n\n"+
"The original Generation run 52719699450 / job 163162087932 failed during checkout of e3ce8bc1049267af93af06f58bd5b19b24052571 with upload-pack: not our ref. Root reported all fourteen fragments and bootstrap passed; the twelve cases and thirteen commands were skipped. The three checkout fetch attempts are retained as observed action behavior. This successor does not retry that missing candidate or claim a current Python, generated catalog, SHA inventory or native result. Root retains the original LOG and artifact custody.\n\n"+
"Execution still requires the unchanged complete bounded output seal before full artifact publication. Failed generation can retain complete evidence when its seal succeeds. A seal failure permits only the existing bounded failure receipt. The selected full-tree inventory must be measured by the actual successful generation; derived metadata counts are not an invented inventory.\n"+
"\n## Preserved predecessor README (historical)\n\n"+R["README.md"]
}]);
return {schema:"p196.hosted-generation.N.metadata-derivation.v1",outputs,pairs,unchanged_operatives:["bundle/generation_runner.py","bundle/test_generation_runner.py","bundle/outercatalog_driver.py","bundle/generation-recipe.json","controller/bootstrap.py"],candidate:{commit:null,tree:N.head.tree,expected_tracked_files:56437},runtime:null,activation:null};
};