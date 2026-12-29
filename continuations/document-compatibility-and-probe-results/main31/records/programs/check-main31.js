return function checkMain31(H,treeHash,X){
 const checks=[];const must=(v,label,detail=null)=>{checks.push({label,pass:!!v,...detail===null?{}:{detail}});if(!v)throw Error(label);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(text,id,label)=>{const p=H.pin(text);for(const k of ["git_blob","bytes","sha256"])must(p[k]===id[k],label+":"+k);};
 const entry=e=>e?{mode:e.mode,type:e.type,sha:e.sha,...e.type==="blob"?{size:e.size}:{}}:null;
 function spans(pair,label){pin(pair.complete_before_utf8,pair.before_identity,label+":before");pin(pair.complete_after_utf8,pair.after_identity,label+":after");
  const apply=(s,offset,old,insert)=>{let at=0,n=0;while(n<offset){const ch=String.fromCodePoint(s.codePointAt(at));n+=H.utf8(ch).length;at+=ch.length;}must(n===offset&&s.slice(at,at+old.length)===old,label+":exact-byte-span");return s.slice(0,at)+insert+s.slice(at+old.length);};
  let value=pair.complete_before_utf8;
  for(const s of pair.sequential_utf8_spans){pin(value,s.before_identity,label+":span-pre");value=apply(value,s.offset_utf8,s.removed_utf8,s.inserted_utf8);pin(value,s.after_identity,label+":span-post");}
  must(value===pair.complete_after_utf8,label+":forward-whole");
  for(const s of [...pair.sequential_utf8_spans].reverse()){pin(value,s.after_identity,label+":inverse-pre");value=apply(value,s.offset_utf8,s.inserted_utf8,s.removed_utf8);pin(value,s.before_identity,label+":inverse-post");}
  must(value===pair.complete_before_utf8,label+":inverse-whole");
 }
 function exactDelta(pairs,operations,label){const byPath=new Map(pairs.map(p=>[p.path,p])),found=[];
  for(const p of pairs){if(p.before)must(treeHash(p.before_entries)===p.before,label+":old-tree:"+p.path);else must(p.before_entries.length===0,label+":empty-before:"+p.path);must(treeHash(p.after_entries)===p.after,label+":new-tree:"+p.path);}
  function walk(path){const p=byPath.get(path);must(!!p,label+":full-node:"+path);const A=new Map(p.before_entries.map(e=>[e.path,e])),B=new Map(p.after_entries.map(e=>[e.path,e]));for(const name of [...new Set([...A.keys(),...B.keys()])].sort()){const a=A.get(name)||null,b=B.get(name)||null,q=path?path+"/"+name:name;if(eq(entry(a),entry(b)))continue;if(a?.type==="tree"||b?.type==="tree"){const sub=byPath.get(q);must(!!sub&&sub.before===(a?.type==="tree"?a.sha:null)&&sub.after===(b?.type==="tree"?b.sha:null),label+":child-binding:"+q);if(a&&a.type!=="tree")found.push({path:q,kind:"DELETE",before:a,after:null});walk(q);if(b&&b.type!=="tree")found.push({path:q,kind:"ADD",before:null,after:b});}else found.push({path:q,kind:!a?"ADD":!b?"DELETE":"MODIFY",before:a,after:b});}}
  walk("");must(found.length===operations.length,label+":operation-count");const indexed=new Map(operations.map(o=>[o.path,o]));must(indexed.size===operations.length,label+":unique-paths");for(const f of found){const op=indexed.get(f.path);must(!!op&&op.kind===f.kind,label+":kind:"+f.path);for(const side of ["before","after"]){let e=op[side];if(e&&e.git_blob)e={mode:e.mode,type:"blob",sha:e.git_blob,size:e.bytes};must(eq(entry(e),entry(f[side])),label+":"+side+":"+f.path);}}
 }
 const rawByHash=new Map(X.history.complete_typed_raw_directories.map(r=>[r.tree,r.entries]));
 must(X.history.topological_order.length===7,"seven-original-commits");
 for(const c of X.history.complete_commit_providers){pin(c.complete_provider_utf8,c.identity,"original-commit-provider:"+c.parsed.sha);must(eq(JSON.parse(c.complete_provider_utf8),c.parsed),"original-commit-complete:"+c.parsed.sha);}
 for(const s of X.history.stages){const pairs=s.raw_pair_selectors.map(r=>({...r,before_entries:r.before?rawByHash.get(r.before):[],after_entries:rawByHash.get(r.after)}));exactDelta(pairs,s.operations,"original-stage:"+s.commit);const root=pairs.find(p=>p.path==="");must(root.before===s.before_tree&&root.after===s.after_tree,"original-stage-root:"+s.commit);}
 exactDelta(X.net.raw_pairs,X.net.operations,"original-net");
 must(X.net.operations.length===1584,"original-net1584");
 exactDelta(X.overlay.raw_pairs,X.operations,"current-physical");
 must(X.operations.length===16&&X.operations.filter(o=>o.kind==="ADD").length===10&&X.operations.filter(o=>o.kind==="MODIFY").length===6,"current16-10A6M0D");
 must(X.overlay.before_tree===X.base.tree,"actual-base-tree");
 must(X.overlay.after_tree===X.expected_tree,"computed-after-tree");
 const root=X.overlay.raw_pairs.find(p=>p.path===""),oldRoot=new Map(root.before_entries.map(e=>[e.path,e])),newRoot=new Map(root.after_entries.map(e=>[e.path,e]));
 for(const [name,e] of oldRoot)must(name==="docs"||name==="tools"||eq(entry(e),entry(newRoot.get(name))),"unchanged-root:"+name);
 must([...oldRoot].filter(([name,e])=>!eq(entry(e),entry(newRoot.get(name)))).map(([name])=>name).join(",")==="docs,tools","only-docs-tools-roots-change");
 must(X.overlay.inverse.restores_tree===X.base.tree,"inverse-restores-accepted-base");
 for(const r of X.overlay.inverse.raw_pairs){must(treeHash(r.before_entries)===r.before,"inverse-raw-before:"+r.path);if(r.after)must(treeHash(r.after_entries)===r.after,"inverse-raw-after:"+r.path);else must(r.after_entries.length===0,"inverse-raw-empty:"+r.path);}
 for(const p of [...X.tool_pairs,...X.metadata_pairs])spans(p,"current-pair:"+p.role);
 for(const p of X.draft_corrections)spans(p,"retained-draft-correction:"+p.role);
 for(const b of X.bodies)pin(b.text,b.identity,"whole-body:"+b.identity.git_blob);
 const byBody=new Map(X.bodies.map(b=>[b.identity.git_blob,b]));
 for(const op of X.operations){const b=byBody.get(op.after.git_blob);must(!!b,"whole-selected-after:"+op.path);pin(b.text,op.after,"selected-after:"+op.path);must(op.after.mode==="100644","exact-selected-mode:"+op.path);if(op.before){const prior=byBody.get(op.before.git_blob);must(!!prior,"whole-selected-before:"+op.path);pin(prior.text,op.before,"selected-before:"+op.path);}if(op.origin){const src=byBody.get(op.origin.git_blob);must(!!src,"whole-origin:"+op.path);pin(src.text,op.origin,"origin:"+op.path);must(op.origin.commit==="8b7561d2708ebabfe445a25cd4d95cbf3b72cf30","fixed-origin:"+op.path);}}
 const before=JSON.parse(byBody.get("e4dbef8e56875ce6ceef9f25e693526270983453").text),after=JSON.parse(X.ledger.text),original=JSON.parse(byBody.get("52a09b32dfa72ce244defd3a93e3db23ef0c543f").text);
 for(const k of Object.keys(before))must(eq(before[k],after[k]),"literal-historical-ledger-field:"+k);
 must(before.changes.length===227&&after.path_mappings.length===1,"historical227and1");
 must(eq(after.document_aliases,original.path_mappings.slice(1))&&after.document_aliases.length===750,"exact750original-citation-aliases");
 const oldNames=new Set(),newNames=new Set();
 for(const m of after.document_aliases){must(!oldNames.has(m.original_prefix)&&!newNames.has(m.current_prefix),"unique-alias:"+m.original_prefix);oldNames.add(m.original_prefix);newNames.add(m.current_prefix);must(!X.operations.some(o=>o.path===m.current_prefix||o.path===m.original_prefix),"alias-document-leaves-untouched:"+m.original_prefix);}
 const aliases=X.origin_map.document_aliases;
 must(aliases.filter(r=>r.current_equals_published).length===17&&aliases.filter(r=>!r.current_equals_published).length===733,"17exact733currentretained");
 must(aliases.filter(r=>r.published_source_to_destination_bytes_equal).length===436&&aliases.filter(r=>!r.published_source_to_destination_bytes_equal).length===314,"436originalmoves314originaledits-preserved");
 const originalOps=new Map(X.net.operations.map(o=>[o.path,o]));
 const currentRows=new Map(X.assessment.rows.map(r=>[r.path,r]));
 for(const a of aliases){const old=originalOps.get(a.mapping.original_prefix),published=originalOps.get(a.mapping.current_prefix),actual=currentRows.get(a.mapping.current_prefix);must(old?.kind==="DELETE"&&published?.kind==="ADD"&&!!actual?.current,"alias-original-join:"+a.mapping.original_prefix);must(a.current_destination.git_blob===actual.current.sha&&a.published_destination.git_blob===published.after.sha,"alias-current-and-published-join:"+a.mapping.current_prefix);}
 const norm=(v)=>typeof v==="string"?(new Map(after.document_aliases.map(m=>[m.original_prefix,m.current_prefix])).get(v)||v):Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.entries(v).map(([k,w])=>[new Map(after.document_aliases.map(m=>[m.original_prefix,m.current_prefix])).get(k)||k,norm(w)])):v;
 const annotationBefore=JSON.parse(byBody.get("50edcca8a6d5dfdf97b6753908edba9b127734b4").text),annotationAfter=JSON.parse(byBody.get("d430a2ca79fa19536763dbddda90b848c60421d8").text);
 must(eq(norm(annotationBefore),annotationAfter),"whole-original-annotation-delta-is-path-alias-only");
 must(Object.keys(annotationBefore.reviewed_sources).length===885&&Object.keys(annotationAfter.reviewed_sources).length===885,"885original-review-statuses-retained");
 const cov=X.coverage.text,audit=X.audit.text,reference=X.reference.text,catalog=X.catalog.text;
 for(const token of ['value.get("document_aliases", value.get("path_mappings", []))','if migration.present and migration.resolve(old) != new:','Invalid document alias array','Ambiguous document move','Invalid document move path'])must(cov.includes(token),"operative-alias-guard:"+token);
 for(const token of ['migration_errors = migration.validate()','kind == "source-path" and live_repo_path is None','ROOT / current in known_files'])must(reference.includes(token),"reference-strict-guard:"+token);
 for(const token of ['if current_digest != expected:','snapshot_tool.is_file()','expected_git_blob','expected_bytes is not None','MAX_MIGRATION_BYTES = 160 * 1024 ** 2'])must(audit.includes(token),"checkpoint-retained-guard:"+token);
 must(catalog.includes("'former_path'")&&catalog.includes("'docs/history/README.md'"),"catalog-former-path-and-history-navigation");
 const manifests=[
  ["b5f31d507f87515418f3c108ea50900e3eff870f","tools/reference_audit_support.py","a9e77e99f1fde768e47b8ca18da3578c873b2ef0"],
  ["438d037ad580d6d835696a3b7868c072b92193cf","../../../tools/research_catalog.py","ca216b91f58b2c4a30a4609466ffee38591aecf0"],
  ...[["tools/audit_checkpoints.py","bea83026fbe4b9b1cf39dbc0c969913236825436"],["tools/reference_audit_support.py","a9e77e99f1fde768e47b8ca18da3578c873b2ef0"],["tools/research_catalog.py","ca216b91f58b2c4a30a4609466ffee38591aecf0"],["tools/source_coverage.py","1968e4eb9273ae86fdb0e907aea47d3d2a001c89"]].map(([path,sha])=>["386903ab28888a908b1b0184de911b9bceeae750",path,sha])
 ];
 for(const [sha,path,tool] of manifests){const m=byBody.get(sha),t=byBody.get(tool);must(!!m&&!!t,"complete-frozen-selector-input:"+path);must(audit.includes(m.identity.sha256)&&audit.includes('"'+path+'"'),"exact-frozen-manifest-target-selector:"+path);const j=JSON.parse(m.text),row=j.files?.[path]||j.entries?.find(r=>r.path===path);must(row?.sha256===t.identity.sha256,"frozen-manifest-tool-hash:"+path);if(row.bytes!==undefined)must(row.bytes===t.identity.bytes,"frozen-manifest-tool-bytes:"+path);const git=row.git_blob||row.git_blob_sha1;if(git)must(git===t.identity.git_blob,"frozen-manifest-tool-git:"+path);}
 const methods=s=>[...s.matchAll(/^    def (test_\w+)\(/gm)].map(m=>m[1]);
 must(methods(X.original_fixture.text).length===4,"four-original-tests-literal");
 must(methods(X.focused_fixture.text).length===8,"eight-focused-tests");
 must(X.focused_fixture.text.includes("audit_preservation.audit(baseline, receipt, exact)")&&X.focused_fixture.text.includes('wrong = dict(receipt, path_mappings=[alias])'),"real-preservation-positive-negative-fixture");
 const inv=X.current_inventory.python;
 must(inv.length===101&&inv.filter(r=>r.path.split("/").length===2).length===98,"current101recursive98root-python");
 const oldTests=inv.filter(r=>/\/test_[^/]+\.py$/.test(r.path));must(oldTests.length===55,"55existing-test-files");
 must(oldTests.reduce((n,r)=>n+methods(byBody.get(r.git_blob).text).length,0)===984,"984-existing-literal-methods");
 for(const t of oldTests)must(!X.operations.some(o=>o.path===t.path),"unchanged-existing-test:"+t.path);
 must(X.caller.after_python_inventory.length===103&&X.caller.counts.after_literal_test_methods===996,"current-source-count-effects");
 const baseProvider=X.base_commit;pin(baseProvider.complete_provider_utf8,baseProvider.identity,"actual-base-commit-provider");
 must(baseProvider.parsed.sha===X.base.commit&&baseProvider.parsed.tree.sha===X.base.tree,"actual-base-selector");
 must(X.base.independent_actual.git_blob==="9ff88b883ab4be2194590829f63979286f15a759"&&X.base.root_adoption.git_blob==="14f0338e4524d594fd83f06ac19bca7b62882b1c","genuine-base-peer-and-adoption");
 must(X.origin_map.authority.actual_candidate===null&&X.origin_map.authority.native_acceptance===null&&X.origin_map.authority.final_INPUT===null,"future-authority-fields-null");
 return {schema:"p196-main31-author-static-result-v1",status:"PASS_STATIC_SOURCE_ONLY",checks,pass_count:checks.length,failed_count:0,physical:{operations:16,added:10,modified:6,deleted:0,raw_directories:X.overlay.raw_pairs.length,unchanged_boundaries:X.overlay.unchanged_boundaries.length,before_tree:X.base.tree,computed_after_tree:X.overlay.after_tree,derived_file_count:39580},source:{current_pairs:7,sequential_spans:X.tool_pairs.concat(X.metadata_pairs).reduce((n,p)=>n+p.sequential_utf8_spans.length,0),original_tests:4,focused_tests:8,all_prior55_test_files_literal:true},qualification:"Complete finite JavaScript source/data/identity checks only. No Python parser, actual fixtures, dynamic caller closure, canonical map whole-read, current kernel replay, native execution, physical tree creation, or ref mutation is claimed."};
};