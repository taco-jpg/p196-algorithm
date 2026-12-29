return function buildFixedReaderOwners(H,E,decode,I){
 const checks=[],need=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(new Error(check),{checks});};
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),triple=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const cat=xs=>{const z=new Uint8Array(xs.reduce((n,x)=>n+x.length,0));let at=0;for(const x of xs){z.set(x,at);at+=x.length;}return z;};
 for(const [k,r]of Object.entries(I))if(r?.raw&&r?.identity)need(k+" whole input identity",triple(H.pin(r.raw),r.identity));
 const T=JSON.parse(I.tooling.raw),C=JSON.parse(I.correspondence.raw),oldAudit=JSON.parse(I.auditRow.raw.slice(0,-2)),oldTest=JSON.parse(I.testRow.raw);
 need("exact historical row framing",I.auditRow.raw.endsWith(",\n")&&!I.testRow.raw.endsWith(",\n"));
 need("unchanged fixed26 domain",T.preservation.replacements.length===12&&T.preservation.appends.length===14);
 const auditOpIndex=T.preservation.replacements.findIndex(x=>x.path==="tools/audit_checkpoints.py"),testOpIndex=T.preservation.appends.findIndex(x=>x.path==="tools/test_documentation_migrated_provenance.py");
 const auditOp=T.preservation.replacements[auditOpIndex],testOp=T.preservation.appends[testOpIndex];
 need("exact selected owner before pins",triple(auditOp.proposed_after,I.auditRow.identity)&&triple(testOp.proposed_after,I.testRow.identity));
 const auditPair=C.pairs.find(p=>p.path===auditOp.path),testPair=C.pairs.find(p=>p.path===testOp.path);
 need("observed old payload mismatch is genuine",oldAudit.new_blob===auditPair.before.git_blob&&oldAudit.new_blob!==auditPair.after.git_blob&&oldTest.blob===testPair.before.git_blob&&oldTest.blob!==testPair.after.git_blob);
 function forward(original,hs,label){
  let cursor=0,pieces=[];
  for(const [i,h]of hs.entries()){const old=H.utf8(h.old);need(label+" original hunk "+i,Number.isInteger(h.offset)&&h.offset>=cursor&&h.offset+old.length<=original.length&&old.every((v,j)=>original[h.offset+j]===v)&&h.old!==h.new);pieces.push(original.slice(cursor,h.offset),H.utf8(h.new));cursor=h.offset+old.length;}
  pieces.push(original.slice(cursor));return cat(pieces);
 }
 function restore(after,hs,label){
  let cursor=0,delta=0,previousEnd=0,pieces=[];
  for(const [i,h]of hs.entries()){const old=H.utf8(h.old),ins=H.utf8(h.new),at=h.offset+delta;need(label+" inverse hunk "+i,h.offset>=previousEnd&&at>=cursor&&at+ins.length<=after.length&&ins.every((v,j)=>after[at+j]===v));pieces.push(after.slice(cursor,at),old);cursor=at+ins.length;delta+=ins.length-old.length;previousEnd=h.offset+old.length;}
  pieces.push(after.slice(cursor));const original=cat(pieces);need(label+" independent full forward replay",triple(H.identity(forward(original,hs,label+" replay")),H.identity(after)));return original;
 }
 const oldAuditRaw=H.utf8(auditPair.before.complete_utf8),newAuditRaw=H.utf8(auditPair.after.complete_utf8);
 need("accepted reader whole before/after",triple(H.identity(oldAuditRaw),auditPair.before)&&triple(H.identity(newAuditRaw),auditPair.after));
 const baseline=restore(oldAuditRaw,oldAudit.content_edits,"inherited audit owner");
 need("exact original baseline restored",triple(H.identity(baseline),auditOp.baseline_original)&&oldAudit.old_blob===auditOp.baseline_original.git_blob);
 const delta=auditPair.forward.map(s=>({offset:s.start,old:s.old,new:s.new}));
 need("exact one current reader change",delta.length===1&&triple(H.identity(forward(oldAuditRaw,delta,"current reader")),auditPair.after));
 function compose(original,oldHs,prior,changes,final){
  need("monotone prior whole",triple(H.identity(forward(original,oldHs,"composed prior")),H.identity(prior)));
  let pieces=[],cursor=0;
  for(const h of oldHs){const a=h.offset,old=H.utf8(h.old),next=H.utf8(h.new);if(cursor<a)pieces.push({kind:"origin",start:cursor,end:a});if(next.length)pieces.push({kind:"literal",bytes:next});cursor=a+old.length;}
  if(cursor<original.length)pieces.push({kind:"origin",start:cursor,end:original.length});
  function section(start,end){const result=[];let position=0;for(const p of pieces){const size=p.kind==="origin"?p.end-p.start:p.bytes.length,a=Math.max(start,position),b=Math.min(end,position+size);if(a<b)result.push(p.kind==="origin"?{kind:"origin",start:p.start+a-position,end:p.start+b-position}:{kind:"literal",bytes:p.bytes.slice(a-position,b-position)});position+=size;}need("prior piece complete length",position===prior.length);return result;}
  let composed=[];cursor=0;
  for(const h of changes){const a=h.offset,old=H.utf8(h.old),next=H.utf8(h.new);need("current piece edit preimage",a>=cursor&&old.every((v,j)=>prior[a+j]===v));composed.push(...section(cursor,a));if(next.length)composed.push({kind:"literal",bytes:next});cursor=a+old.length;}
  composed.push(...section(cursor,prior.length));need("composed piece whole current",triple(H.identity(cat(composed.map(p=>p.kind==="origin"?original.slice(p.start,p.end):p.bytes))),H.identity(final)));
  const hs=[];let pending=[];cursor=0;
  for(const p of composed){if(p.kind==="literal"){pending.push(p.bytes);continue;}need("surviving original pieces monotone",p.start>=cursor);const old=original.slice(cursor,p.start),next=cat(pending);if(!triple(H.identity(old),H.identity(next)))hs.push({offset:cursor,old:decode(old),new:decode(next)});pending=[];cursor=p.end;}
  const old=original.slice(cursor),next=cat(pending);if(!triple(H.identity(old),H.identity(next)))hs.push({offset:cursor,old:decode(old),new:decode(next)});
  need("complete new original-to-current forward",triple(H.identity(forward(original,hs,"new composed audit")),H.identity(final)));
  need("complete new current-to-original inverse",triple(H.identity(restore(final,hs,"new composed audit")),H.identity(original)));
  return hs;
 }
 const composed=compose(baseline,oldAudit.content_edits,oldAuditRaw,delta,newAuditRaw);
 need("same56 baseline hunk boundaries",composed.length===oldAudit.content_edits.length&&composed.every((h,i)=>h.offset===oldAudit.content_edits[i].offset&&h.old===oldAudit.content_edits[i].old));
 const changedHunks=composed.map((h,i)=>h.new!==oldAudit.content_edits[i].new?i:null).filter(x=>x!==null);
 need("one prior literal hunk changes",changedHunks.length===1);
 const support={schema:"p196.fixed-owner-map-reader-compatibility.v1",scope:"Exact accepted canonical map-reader envelope and existing focused fixture; all original map preimages and historical provenance remain literal.",source:I.source.identity,source_review:I.sourcePeer.identity,correspondence:I.correspondence.identity,original_baseline_unchanged:true,actual_runtime:null};
 const ae=E.editor(I.auditRow.raw.slice(0,-2),"selected-audit-proposed-owner");
 ae.replace(["new_blob"],auditPair.after.git_blob);
 for(const j of changedHunks)ae.replace(["content_edits",j,"new"],composed[j].new);
 ae.append("current_map_reader_compatibility",{...support,prior_owner_row:I.auditRow.identity,prior_payload:{bytes:auditPair.before.bytes,sha256:auditPair.before.sha256,git_blob:auditPair.before.git_blob},current_payload:{bytes:auditPair.after.bytes,sha256:auditPair.after.sha256,git_blob:auditPair.after.git_blob},original_payload:clone(auditOp.baseline_original),composed_baseline_hunks:composed.length,changed_inherited_hunk_indices:changedHunks,whole_original_forward_inverse:true,historical_followups_preserved:true});
 const auditCorePair=ae.finish();
 const auditOwnerPair={...auditCorePair,before:{identity:I.auditRow.identity,complete_utf8:I.auditRow.raw},after:{identity:H.pin(auditCorePair.after.complete_utf8+",\n"),complete_utf8:auditCorePair.after.complete_utf8+",\n"},preserved_terminal_separator:",\n"};
 const newAuditRow=JSON.parse(auditCorePair.after.complete_utf8);
 need("all unrelated audit fields literal decoded",Object.keys(oldAudit).filter(k=>!["new_blob","content_edits"].includes(k)).every(k=>eq(oldAudit[k],newAuditRow[k])));
 need("all unrelated55 audit hunks exact",oldAudit.content_edits.every((h,i)=>changedHunks.includes(i)||eq(h,newAuditRow.content_edits[i])));
 const te=E.editor(I.testRow.raw,"selected-documentation-fixture-owner");
 for(const k of ["blob","bytes","sha256"])te.replace([k],k==="blob"?testPair.after.git_blob:testPair.after[k]);
 const testHunks=testPair.forward.map(s=>({offset:s.start,old:s.old,new:s.new}));
 need("fixture full original-to-current forward",triple(H.identity(forward(H.utf8(testPair.before.complete_utf8),testHunks,"fixture current")),testPair.after));
 need("fixture full current-to-original inverse",triple(H.identity(restore(H.utf8(testPair.after.complete_utf8),testHunks,"fixture current")),testPair.before));
 te.append("current_map_reader_compatibility",{...support,prior_owner_row:I.testRow.identity,prior_payload:{bytes:testPair.before.bytes,sha256:testPair.before.sha256,git_blob:testPair.before.git_blob},current_payload:{bytes:testPair.after.bytes,sha256:testPair.after.sha256,git_blob:testPair.after.git_blob},complete_original_coordinate_hunks:testHunks,whole_original_forward_inverse:true,historical_provenance_preserved:true});
 const testOwnerPair=te.finish(),newTestRow=JSON.parse(testOwnerPair.after.complete_utf8);
 need("all unrelated fixture owner fields literal decoded",Object.keys(oldTest).filter(k=>!["blob","bytes","sha256"].includes(k)).every(k=>eq(oldTest[k],newTestRow[k])));
 const carrier={schema:"p196.accounting.fixed-current-owner-row-carrier.v1",author:"/root/union_lean_inputs",previous_tooling:I.tooling.identity,accepted_canonical_SOURCE:I.source.identity,accepted_canonical_review:I.sourcePeer.identity,records:[{kind:"owner-replacement",path:auditOp.path,pointer:auditOp.json_pointer,identity:auditOwnerPair.after.identity,complete_utf8:auditOwnerPair.after.complete_utf8},{kind:"owner-append",path:testOp.path,identity:testOwnerPair.after.identity,complete_utf8:testOwnerPair.after.complete_utf8}],qualification:"Exactly two proposed owner bodies. Existing actual raw-map preimages and every other fixed owner row remain unchanged. This carrier is DATA, not a new worker predicate or runtime result."};
 const carrierRaw=JSON.stringify(carrier)+"\n",carrierPin=H.pin(carrierRaw);
 const auditNext=clone(auditOp);auditNext.proposed_after=auditOwnerPair.after.identity;auditNext.inverse.from=auditOwnerPair.after.identity;auditNext.proposed_after_body={carrier:carrierPin,selector:"/records/0/complete_utf8",identity:auditOwnerPair.after.identity};
 const testNext=clone(testOp);testNext.proposed_after=testOwnerPair.after.identity;testNext.inverse.expected=testOwnerPair.after.identity;testNext.proposed_after_body={carrier:carrierPin,selector:"/records/1/complete_utf8",identity:testOwnerPair.after.identity};testNext.source19_original_append_row_unchanged=false;
 const tool=E.editor(I.tooling.raw,"selected-fixed-tooling-current-reader-DATA");
 for(const [path,value]of [[["preservation","replacements",auditOpIndex,"proposed_after"],auditNext.proposed_after],[["preservation","replacements",auditOpIndex,"inverse","from"],auditNext.inverse.from],[["preservation","replacements",auditOpIndex,"proposed_after_body"],auditNext.proposed_after_body],[["preservation","appends",testOpIndex,"proposed_after"],testNext.proposed_after],[["preservation","appends",testOpIndex,"inverse","expected"],testNext.inverse.expected],[["preservation","appends",testOpIndex,"proposed_after_body"],testNext.proposed_after_body],[["preservation","appends",testOpIndex,"source19_original_append_row_unchanged"],false]])tool.replace(path,value);
 tool.append("current_fixed_owner_map_reader_compatibility",{schema:"p196.fixed-tooling-reader-current-selection.v1",author:"/root/union_lean_inputs",previous_tooling:I.tooling.identity,accepted_SOURCE:I.source.identity,accepted_SOURCE_review:I.sourcePeer.identity,complete_source_correspondence:I.correspondence.identity,owner_carrier:carrierPin,rows:[{path:auditOp.path,collection:"edits",pointer:auditOp.json_pointer,actual_original_map_preimage:auditOp.current_before,prior_proposed:auditOp.proposed_after,current_proposed:auditOwnerPair.after.identity,prior_payload:auditPair.before.git_blob,current_payload:auditPair.after.git_blob,original_payload:auditOp.baseline_original},{path:testOp.path,collection:"new_files",prior_proposed:testOp.proposed_after,current_proposed:testOwnerPair.after.identity,prior_payload:testPair.before.git_blob,current_payload:testPair.after.git_blob,original_absence:testOp.absence}],preserved_fixed_path_count:26,preserved_other_selected_owner_operations:24,preserved_replacements:12,preserved_appends:14,prior_payload_operations_and_source_inventory:"Preserved literal historical predecessor records. The two current operative preservation rows and their complete current derivations are selected by this field.",existing_accounting_review_binding:"Unchanged; no historical helper review is relabelled as approval of these current owner rows.",independent_current_DATA_review:null,actual_map:null,actual_runtime:null});
 const toolingPair=tool.finish(),after=JSON.parse(toolingPair.after.complete_utf8);
 need("current exact26 path universe",eq(after.preservation.replacements.map(o=>[o.collection,o.path]),T.preservation.replacements.map(o=>[o.collection,o.path]))&&eq(after.preservation.appends.map(o=>[o.collection,o.path]),T.preservation.appends.map(o=>[o.collection,o.path])));
 for(const [i,op]of T.preservation.replacements.entries())if(i!==auditOpIndex)need("unchanged replacement "+i,eq(op,after.preservation.replacements[i]));
 for(const [i,op]of T.preservation.appends.entries())if(i!==testOpIndex)need("unchanged append "+i,eq(op,after.preservation.appends[i]));
 need("actual original audit map preimage literal",eq(after.preservation.replacements[auditOpIndex].current_before_body,auditOp.current_before_body)&&eq(after.preservation.replacements[auditOpIndex].current_before,auditOp.current_before)&&after.preservation.replacements[auditOpIndex].raw_byte_offset===auditOp.raw_byte_offset);
 need("all other historical tooling top fields literal",Object.keys(T).filter(k=>k!=="preservation").every(k=>eq(T[k],after[k])));
 need("genuine accounting helper binding literal",eq(after.accounting_followup.review_complete.binding,T.accounting_followup.review_complete.binding));
 need("worker fixed_rows current targets",newAuditRow.new_blob===auditPair.after.git_blob&&newTestRow.blob===testPair.after.git_blob&&newTestRow.mode==="100644");
 function verifyPair(p){const apply=(raw,spans)=>{let b=H.utf8(raw);for(const s of spans){const old=H.utf8(s.delete_utf8);need(p.role+" span preimage",old.every((v,i)=>b[s.offset_utf8+i]===v));b=cat([b.slice(0,s.offset_utf8),H.utf8(s.insert_utf8),b.slice(s.offset_utf8+old.length)]);}return H.identity(b);};need(p.role+" complete original bytes forward",triple(apply(p.before.complete_utf8,p.forward.spans),p.after.identity));need(p.role+" complete current bytes inverse",triple(apply(p.after.complete_utf8,p.inverse.spans),p.before.identity));}
 for(const p of [auditOwnerPair,testOwnerPair,toolingPair])verifyPair(p);
 return{auditOwnerPair,testOwnerPair,toolingPair,carrierRaw,carrier,carrierPin,baseline_original:{identity:H.identity(baseline),complete_utf8:decode(baseline)},composed_hunks:composed,changed_inherited_hunks:changedHunks,checks,editor_checks:E.checks,check_count:checks.length+E.checks.length,all_pass:checks.every(x=>x.pass)&&E.checks.every(x=>x.pass),counts:{proposed_owner_rows_changed:2,unchanged_fixed_owner_operations:24,whole_pairs:3,forward_spans:[auditOwnerPair,testOwnerPair,toolingPair].reduce((n,p)=>n+p.forward.spans.length,0),baseline_audit_hunks:composed.length,changed_baseline_hunks:changedHunks.length}};
};