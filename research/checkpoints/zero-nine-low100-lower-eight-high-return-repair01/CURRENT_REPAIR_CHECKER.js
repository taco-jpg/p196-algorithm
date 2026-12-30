function review288Repair(inputs, fingerprint, makeTypeReader) {
 const out=[]; const add=(check,pass,detail)=>out.push({check,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=JSON.parse(inputs.delta.body), old=inputs.previous.body,cur=inputs.current.body;
 for(const [name,r] of Object.entries(inputs)) add("whole input "+name,same(fingerprint(r.body),r.pin),r.pin);
 add("delta preimage binding",same(d.original,inputs.previous.pin));
 add("delta candidate binding",same(d.repaired,inputs.current.pin));
 add("unchanged full audit binding",same(d.full_audit_unchanged,inputs.audit.pin));
 add("actual parent source binding",same(d.parent_source,inputs.parent.pin));
 add("actual parent admission binding",d.parent_admission.git_blob_sha1===inputs.parent_admission.pin.git_blob_sha1&&d.parent_admission.bytes===inputs.parent_admission.pin.bytes&&d.parent_admission.sha256===inputs.parent_admission.pin.sha256);
 add("exactly two replacement groups",d.edits.length===2);
 let f=old;
 for(let i=0;i<d.edits.length;i++){const e=d.edits[i];add("unique old span "+i,f.split(e.old_text).length-1===1);f=f.replace(e.old_text,e.new_text);}
 add("whole forward equality",f===cur);
 let inv=cur;
 for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];add("unique new span "+i,inv.split(e.new_text).length-1===1);inv=inv.replace(e.new_text,e.old_text);}
 add("whole inverse equality",inv===old);
 const macro=d.edits[1].new_text.slice(0,d.edits[1].new_text.indexOf("private theorem "));
 add("exact local private-name resolver",macro==='local macro "retainedLow010High111" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `OneEightLow111ZeroNineLow100SixExitExclusionCore\n    `P196.Research.OneEightLow111ZeroNineLow100SixExitExclusion.low010_high111_above_sixteen))\n\n');
 const clean=cur.replace(macro,"");
 const names=b=>[...b.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
 const nn=names(old); add("declaration inventory unchanged",same(nn,names(clean)),{count:nn.length});
 function spans(b){const starts=[...b.matchAll(/^(?:private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];return starts.map((m,i)=>({name:m[2],text:b.slice(m.index,i+1<starts.length?starts[i+1].index:b.indexOf("#check",m.index))}));}
 const a=spans(old),b=spans(clean);
 add("all other declaration spans exact",a.every((r,i)=>r.name==="low010_high111_above_sixteen"||r.text===b[i].text),{unchanged:a.length-1});
 const reader=makeTypeReader(),name="low010_high111_above_sixteen";
 const before=reader.declaration(old,name),after=reader.declaration(cur,name),parent=reader.declaration(inputs.parent.body,name);
 add("private header unchanged",before.header===after.header);
 add("actual admitted private header identical",after.header===parent.header);
 add("all fifteen arguments forwarded in original order",after.body==="by\n  exact retainedLow010High111 u t r a b c\n    _uBound _aBit _bBit _cBit tRow rRow _uHigh _tHigh _rHigh");
 add("complete argument and result types match",same(after.groups,parent.groups)&&same(after.resultAst,parent.resultAst),{input_count:after.groups.length});
 add("only standard private-name import added",same([...cur.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...old.matchAll(/^import (.+)$/gm)].map(m=>m[1]).concat(["Lean.PrivateName"])));
 add("options unchanged",same(cur.match(/^set_option .*$/gm),old.match(/^set_option .*$/gm)));
 add("source queries unchanged",same(cur.match(/^#(?:check|print axioms) .*$/gm),old.match(/^#(?:check|print axioms) .*$/gm)));
 add("audit query inventory retained",(inputs.audit.body.match(/^#(?:check|print axioms) /gm)||[]).length===2);
 add("no added proof admission",!/(?:^|\s)(?:sorry|admit|native_decide)(?:\s|$)/m.test(after.body));
 add("new body contains no finite recomputation or omega",!(/\b(?:decide|omega|simp_all|Fin)\b/.test(after.body)));
 const p=JSON.parse(inputs.parent_admission.body);
 add("admission selects exact parent module",p.module==="OneEightLow111ZeroNineLow100SixExitExclusionCore");
 add("admission selects actual parent source",p.source.git_blob_sha1===inputs.parent.pin.git_blob_sha1&&p.source.bytes===inputs.parent.pin.bytes&&p.source.sha256===inputs.parent.pin.sha256);
 add("admission records all three gates",p.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&same(p.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"]));
 add("admission rejects sorryAx",!p.allowed_axioms.includes("sorryAx"));
 const prior=JSON.parse(inputs.prior_peer.body);
 add("prior review binds exact failed preimage and audit",same(prior.source,inputs.previous.pin)&&same(prior.full_literal_audit,inputs.audit.pin));
 add("retained original22 and literal inventory",prior.inventory.original_inputs===22&&prior.inventory.full_literal_inputs===22&&prior.inventory.literal_declarations===1);
 const errs=[...inputs.failure.body.matchAll(/^.+\.lean:(\d+):(\d+): error:/gm)];
 add("complete original log has exactly one reported error",errs.length===1&&errs[0][1]==="66"&&errs[0][2]==="29");
 add("actual error is removed private tBound omega",old.split("\n")[65].trim()==="have tBound : t≤13 := by omega"&&d.edits[1].old_text.includes("have tBound : t≤13 := by omega")&&!after.body.includes("tBound"));
 add("failed recovery axiom output remains historical",inputs.failure.body.includes("sorryAx"));
 add("actual598 private-name pattern is retained precedent",inputs.precedent_source.body.includes("Lean.mkPrivateNameCore")&&inputs.precedent_source.body.startsWith("import Lean.PrivateName"));
 const ap=JSON.parse(inputs.precedent_admission.body);
 add("actual598 admission binds precedent source",JSON.stringify(ap).includes(inputs.precedent_source.pin.git_blob_sha1));
 return out;
}