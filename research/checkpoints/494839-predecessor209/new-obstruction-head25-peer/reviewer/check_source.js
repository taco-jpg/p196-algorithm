function checkNewCompositionSources(B,H){
 const checks=[];function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decode=b=>{let out="";for(let i=0;i<b.length;){let c=b[i++];if(c<128)out+=String.fromCharCode(c);else if(c<224)out+=String.fromCharCode(((c&31)<<6)|(b[i++]&63));else if(c<240)out+=String.fromCharCode(((c&15)<<12)|((b[i++]&63)<<6)|(b[i++]&63));else{let n=((c&7)<<18)|((b[i++]&63)<<12)|((b[i++]&63)<<6)|(b[i++]&63);n-=65536;out+=String.fromCharCode(55296+(n>>10),56320+(n&1023));}}return out;};
 for(const [sha,F] of Object.entries(B.files))ck("whole:"+sha,eq(H.pin(F.text),F.pin),F.pin);
 for(const r of [...B.api.own,...B.api.called]){const F=B.files[r.source.git_blob],b=H.utf8(F.text),id=r.qualified_name;ck(id+":source",eq(F.pin,r.source));ck(id+":full",eq(H.pin(r.full),r.full_pin));ck(id+":type",eq(H.pin(r.type),r.type_pin));ck(id+":body",eq(H.pin(r.body),r.body_pin));ck(id+":join",r.type+r.separator+r.body===r.full);ck(id+":interval",decode(b.slice(r.start_byte,r.end_byte))===r.full);}
 for(const [name,o,n]of B.repairs){ck(name+":whole-forward",n.text===o.text.replace("open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\n","open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen PrefixTreeMixedDepth\n"));ck(name+":whole-inverse",n.text.replace("open PrefixTreeMixedDepth\n","")===o.text);ck(name+":declaration-suffix",n.text.slice(n.text.indexOf("def witnessSource"))===o.text.slice(o.text.indexOf("def witnessSource")));ck(name+":prints",eq(n.text.match(/^#print axioms .+$/gm),o.text.match(/^#print axioms .+$/gm)));}
 const ownNames=B.api.own.map(r=>r.name);ck("own-count",ownNames.length===12);
 const obstruction=B.api.own.filter(r=>r.namespace.endsWith("FreshForced24Code0Obstruction"));ck("obstruction-declarations",eq(obstruction.map(r=>r.name),["witnessSource","witnessInlet","witness_source_mem","witness_target_exact","witness_facts","certificate_impossible"]));
 const w=B.witness;const src=obstruction.find(r=>r.name==="witnessSource");ck("exact-witness-source",src.body.trim()===JSON.stringify(w.source));
 ck("exact-witness-ordinal",w.ordinal===972&&w.source_index===486&&w.inward===0&&w.implication===false);
 ck("witness-antecedents",w.gate.value===true&&w.edge.value===true&&w.target_guard===true);
 ck("witness-stored-negative",!w.membership.one&&!w.membership.two&&!w.membership.three);
 ck("exact-witness-target",obstruction.find(r=>r.name==="witness_target_exact").type.includes("="+JSON.stringify(w.target)));
 const cert=B.api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16FreshForced24Code0Step.Certificate");
 ck("certificate-source",cert.body.includes("Terminal22Selected16Fresh.forced24_0At"));
 for(const part of ["Terminal22Preimage171Earlier.oneTree25","Terminal22Preimage171Earlier.twoTree25","(.leaf Terminal22Selected16Fresh.fresh25Tree)","(gateThree 0) (oneGuard 25)"])ck("certificate-destination:"+part,cert.body.includes(part));
 const contrad=obstruction.find(r=>r.name==="certificate_impossible");ck("certificate-specialized-same-inlet",contrad.body.includes("(h witnessInlet) witnessSource witness_source_mem"));
 ck("certificate-three-hypotheses",contrad.body.includes("implication witness_facts.1 witness_facts.2.1 witness_facts.2.2.1"));
 ck("certificate-negative-rewrite",contrad.body.includes("rw [witness_facts.2.2.2] at membership")&&contrad.body.includes("cases membership"));
 ck("current-namespace-open",B.repairs[0][2].text.includes("open PrefixTreeMixedDepth\n"));
 const head=B.api.own.filter(r=>r.namespace.endsWith("FreshHead25Excluded"));ck("six-compositions",head.length===6);
 const premises=["(width : Nat)","(rows : List (List Nat))","(hc : capsB width rows=true)","(b : Nat)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)"];
 for(const r of head){for(const p of premises)ck(r.name+":premise:"+p,r.type.includes(p));ck(r.name+":false",r.type.trim().endsWith("False"));ck(r.name+":no-extra-code",!r.type.includes("Fin 8")&&!r.type.includes("hremaining")&&!r.type.includes("residual24Rows"));ck(r.name+":same-caps-base",r.body.includes("width rows hc b hb"));}
 const c=(full)=>B.api.called.find(r=>r.qualified_name===full);
 ck("phase27-seed-alias",c("W20ScalarT240.Terminal22Selected16FreshResidual27Through36.seedRows").body.trim()==="Terminal22Selected16FreshHead25Through27.pAt27");
 ck("phase36-seed-alias",c("W20ScalarT240.Terminal22Selected16FreshResidual36Through45.seedRows").body.trim()==="Terminal22Selected16FreshResidual36ProviderPartition.unmatchedRows");
 ck("same-head25-literal",c("W20ScalarT240.Terminal22Selected16FreshHead25Through27.head25").body.trim()===c("W20ScalarT240.Terminal22Selected16FreshResidual25.head25").body.trim());
 const edges=[["caps_unmatched45_excluded","caps_unmatched45_cover18","caps_residual53_compact_excluded"],["caps_rows45_excluded","caps_phase45_unmatched","caps_unmatched45_excluded"],["caps_unmatched36_excluded","caps_entry36_endpoint45","caps_rows45_excluded"],["caps_seed27_excluded","caps_endpoint36_unmatched","caps_unmatched36_excluded"],["caps_head25_excluded","caps_head25_endpoint27","caps_seed27_excluded"],["caps_residual25_excluded","residual25_prefix","caps_head25_excluded"]];
 for(const [n,a,b] of edges){const r=head.find(x=>x.name===n);ck(n+":first-exact-supplier",r.body.includes(a));ck(n+":second-exact-supplier",r.body.includes(b));}
 ck("fresh53-conjunct-selection",head.find(r=>r.name==="caps_unmatched45_excluded").body.includes("hentry).2"));
 ck("head25-width12-retained",c("W20ScalarT240.Terminal22Selected16FreshHead25Through27.caps_head25_endpoint27").type.includes("(hw12 : 12≤width)"));
 ck("compact-width4-retained",c("W20ScalarT240.Terminal22Selected16Fresh18CompactObstruction.caps_residual53_compact_excluded").type.includes("(hw4 : 4≤width)"));
 ck("residual25-take-composition",head.find(r=>r.name==="caps_residual25_excluded").body.includes("simpa only [List.take_take] using hp"));
 for(const f of [B.repairs[0][2],B.head])ck("no-forbidden:"+f.pin.git_blob,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(f.text.replace(/\/--[\s\S]*?\*\//g,"").replace(/\/\-[\s\S]*?\-\//g,"")));
 ck("new-prints10",(B.repairs[0][2].text.match(/^#print axioms /gm)||[]).length+(B.head.text.match(/^#print axioms /gm)||[]).length===10);
 const graph=new Map(B.graph.records.map(r=>[r.module,r.imports]));for(const r of B.api.source_map)for(const mod of r.modules){const F=B.files[r.source.git_blob];graph.set(mod,[...F.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]));}
 for(const [root,targets]of B.importTargets){const seen=new Set(),stack=[root];while(stack.length){const n=stack.pop();if(seen.has(n))continue;seen.add(n);for(const x of graph.get(n)||[])stack.push(x);}for(const t of targets)ck("reachable:"+root+":"+t,seen.has(t));}
 return {schema:"p196-two-new-composition-source-peer-comparison-v1",status:checks.every(c=>c.pass)?"CLOSED_SOURCE_ONLY_NATIVE_PENDING":"FAIL",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,own:12,called:B.api.called.length,whole_sources:Object.keys(B.files).length,new_prints:10},checks,execution:{physical_evaluations:0,finite_predicate_calls:0,native_calls:0,original_replay:0},qualification:"Original source/control and saved-output observations reused. Namespace-only repairs have independent Root delta peer. No finite proof was executed."};
}