function checkProfileFragmentsRepair(input,H) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const k of ["source","old_source","inverse","stdout","driver","old_driver"]) ck(k+" byte identity",H.equal(H.textPin(input[k].raw),input[k].pin));
 const old=input.old_source.raw,now=input.source.raw,iv=JSON.parse(input.inverse.raw);
 ck("old measured source identity",input.old_source.pin.git_blob==="9819d0cd02a535246a91f6e1406fe5743e0552d8");
 ck("new source identity",input.source.pin.git_blob==="a105104b592887e73f5e6e88cd3633052ae420e9");
 ck("inverse before",iv.before.text===old&&H.equal(pin(iv.before),input.old_source.pin));
 ck("inverse after",iv.after.text===now&&H.equal(pin(iv.after),input.source.pin));
 ck("original diagnostic",H.equal(iv.original_stdout,input.stdout.pin));
 ck("sequential offsets",iv.offset_unit==="UTF16_SEQUENTIAL_INTERMEDIATE");
 const expected=[
 ["  · simp only [pushRun,if_pos hn,hn,List.replicate_zero,List.nil_append]","  · simp only [pushRun,if_pos hn,hn,ite_true,List.replicate_zero,List.nil_append]"],
 ["          simp only [pushRun,if_neg hn,if_pos rfl,expand]","          simp only [pushRun,if_neg hn,if_pos rfl,ite_true,expand]"],
 ["  · rw [pushProfile,if_pos ho]","  · rw [pushProfile.eq_def,if_pos ho]"],
 ["  change (ps[i]).2=(ps.getD i.val (0,none)).2","  change (ps[i.val]).2=(ps.getD i.val (0,none)).2"]];
 ck("exact four operations",iv.operations.length===4);
 let x=old;iv.operations.forEach((o,i)=>{ck("operation "+i+" literal",o.before===expected[i][0]&&o.after===expected[i][1]);ck("operation "+i+" location",x.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);x=x.slice(0,o.offset_utf16)+o.after+x.slice(o.offset_utf16+o.before.length);});
 ck("whole forward",x===now);for(const o of [...iv.operations].reverse()){ck("reverse location "+o.offset_utf16,x.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);x=x.slice(0,o.offset_utf16)+o.before+x.slice(o.offset_utf16+o.after.length);}ck("whole reverse",x===old);
 const decls=s=>{const m=[...s.matchAll(/^(private )?(abbrev|def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return m.map((v,i)=>{const text=s.slice(v.index,i+1<m.length?m[i+1].index:s.indexOf("#print axioms",v.index));const a=text.indexOf(":="),b=text.search(/\n  \|/);const e=Math.min(a<0?Infinity:a,b<0?Infinity:b);return{name:v[3],kind:v[2],private:!!v[1],text,header:text.slice(0,e).trimEnd()};});};
 const od=decls(old),nd=decls(now);ck("31 declarations",nd.length===31&&od.length===31);ck("24 public declarations",nd.filter(d=>!d.private).length===24);
 const changed=new Set(["push_expand","rank_push","rank_eq_getD"]);
 od.forEach((d,i)=>{const n=nd[i];ck("name "+d.name,n.name===d.name&&n.kind===d.kind&&n.private===d.private);ck("header "+d.name,n.header===d.header);if(!changed.has(d.name))ck("unchanged whole declaration "+d.name,n.text===d.text);});
 ck("driver literal",input.driver.raw===input.old_driver.raw);
 ck("driver hash unchanged",H.equal(input.driver.pin,input.old_driver.pin)&&input.driver.pin.git_blob==="da02986787704c5e1f1e7af2afed32fec067c38a");
 ck("24 complete types",input.types.length===24);
 for(const [i,t] of input.types.entries()){const n=nd.find(d=>d.name===t.source_declaration_name);ck("public header "+i,n&&n.header===t.complete_source_header);ck("complete example "+i,input.driver.raw.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);ck("example identity "+i,H.equal(H.textPin(t.complete_imported_example),t.imported_example_identity));ck("example declaration "+i,t.complete_imported_example.endsWith("@"+t.qualified_name));ck("source row "+i,H.equal(t.source,input.old_source.pin));ck("driver row "+i,H.equal(t.driver,input.driver.pin));}
 const labels=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);ck("source audits literal",H.equal(labels(old),labels(now)));ck("four source audits",labels(now).length===4);ck("qualified driver audits",H.equal(labels(input.driver.raw),input.old_target.audits));ck("source labels",H.equal(labels(now),input.old_target.literal_ordered_audits));
 ck("imports literal",H.equal(old.match(/^import .+$/gm),now.match(/^import .+$/gm)));ck("options literal",H.equal(old.match(/^set_option .+$/gm),now.match(/^set_option .+$/gm)));ck("no proof placeholders",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(now));
 ck("diagnostic true branches",input.stdout.raw.includes("if True")&&input.stdout.raw.includes(":146:2:")&&input.stdout.raw.includes(":155:14:"));ck("diagnostic equation",input.stdout.raw.includes("pushProfile.eq_def"));ck("diagnostic index",input.stdout.raw.includes("ps[i].snd = ps[↑i].snd"));
 return {schema:"P196_PROFILE_FRAGMENTS_MEASURED_REPAIR_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
