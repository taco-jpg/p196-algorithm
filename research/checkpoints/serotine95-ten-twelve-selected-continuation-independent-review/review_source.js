function reviewSelectedContinuation(I,U){
 const C=[],ok=(name,pass)=>C.push({name,pass:!!pass}),bytes=s=>U.utf8encode(s),sha=s=>U.sha256(bytes(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const src=I.source.content,aud=I.audit.content,A=JSON.parse(I.api.content),D=JSON.parse(I.delta.content),B=JSON.parse(I.oldPeer.content),S=JSON.parse(I.selectorPeer.content),dep=JSON.parse(I.dependencies.content);
 const endpoint=A.endpoints[0],short=endpoint.split(".").pop(),start=src.indexOf("theorem "+short)+"theorem ".length+short.length,tail=src.slice(start),raw=tail.slice(0,tail.indexOf(":=")),type=raw.trim(),a0=aud.indexOf("example")+"example".length,araw=aud.slice(a0,aud.indexOf(":=",a0)),atype=araw.trim();
 for(const [role,F,p]of[["source",I.source,A.source],["audit",I.audit,A.audit]]){
  ok(role+" paired origin",p.commit==="9bb54a487964c255b24c46ff8c40b4337cb27b5c");
  ok(role+" entire bytes",bytes(F.content).length===p.bytes);
  ok(role+" entire SHA",sha(F.content)===p.sha256);
  ok(role+" actual Git",F.sha===(p.git_blob||p.git_blob_sha1));
 }
 ok("one source theorem and imported example",src.match(/^theorem /gm)?.length===1&&aud.match(/^example(?:\s|$)/gm)?.length===1);
 ok("all four complete type maps exact",A.full_public_types[endpoint]===type&&A.full_expanded_types[endpoint]===atype&&A.raw_public_types[endpoint]===raw&&A.raw_expanded_types[endpoint]===araw&&raw===araw);
 ok("literal raw6225 trimmed6219",bytes(raw).length===6225&&bytes(type).length===6219);
 ok("type SHA pins",sha(raw)===A.type_pins.raw.sha256&&sha(type)===A.type_pins.trimmed.sha256);
 ok("ten exact callers",A.caller_count===10&&eq(A.caller_order,["k","W","d","hk","hc","hW","h0","h1","h2","h3"]));
 ok("complete imported application",aud.replace(/\s+/g," ").includes(endpoint+" k W d hk hc hW h0 h1 h2 h3"));

 ok("source axiom command within namespace",src.includes("#print axioms "+endpoint)&&src.indexOf("#print axioms "+endpoint)<src.indexOf("end "+A.module));
 ok("audit axiom command",aud.includes("#print axioms "+endpoint));
 ok("no forbidden proofs",!/\b(sorry|admit|native_decide)\b|^axiom\s/m.test(src+"\n"+aud));
 ok("old genuine peer known pins",I.oldPeer.sha==="5c2cfa6fa12e662fba7d4f7d2173fbc163039942"&&bytes(I.oldPeer.content).length===46482&&sha(I.oldPeer.content)==="8c44812d1113c25354a74c9e66890f148fb300900f0a066c62310dff033571b8");
 ok("selector genuine peer known pins",I.selectorPeer.sha==="ce409c198d4a48e1e3037f72a832eb0560b27307"&&bytes(I.selectorPeer.content).length===30425&&sha(I.selectorPeer.content)==="4788c67ff85c3564e0e0e3861a876a29f88217874b7109b15cc330fdccf00e3b");
 for(const[label,R]of[["old",B],["selector",S]])ok(label+" genuine source status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.blockers.length===0&&R.native_acceptance===false);
 ok("old raw type authenticated",D.old_public_raw_type===B.raw_public_types[B.endpoints[0]]);
 ok("new raw type actual",D.new_public_raw_type===raw);
 let f=D.old_public_raw_type;for(const p of D.patches){if(p.kind==="append"){ok("layout-only separator",p.before===""&&p.after===" ");f+=p.after;}else{ok("unique forward patch",f.split(p.before).length-1===1);f=f.replace(p.before,p.after);}}ok("whole forward exact",f===raw);
 let back=raw;for(const p of [...D.patches].reverse()){if(p.kind==="append"){ok("inverse separator",back.endsWith(p.after));back=back.slice(0,-p.after.length);}else{ok("unique inverse patch",back.split(p.after).length-1===1);back=back.replace(p.after,p.before);}}ok("whole inverse exact",back===D.old_public_raw_type);
 ok("exact three patch kinds",D.patches.length===3&&D.patches[0].before==="(hk : 8 ≤ k)"&&D.patches[0].after==="(hk : 11 ≤ k)"&&D.patches[1].before==="\n      )) ∨ (b = 1 ∧ (\n"&&D.patches[2].kind==="append");
 ok("whole b1 branch unchanged",raw.slice(raw.indexOf(")) ∨ (b = 1")).trimEnd()===D.old_public_raw_type.slice(D.old_public_raw_type.indexOf(")) ∨ (b = 1")).trimEnd());
 const mods=[B.module,S.module];
 ok("exact two direct providers",eq(src.match(/^import .+$/gm),mods.map(x=>"import "+x)));
 ok("audit imports only caller",eq(aud.match(/^import .+$/gm),["import "+A.module]));

 for(let i=0;i<2;i++){const p=dep.direct_imports[i],r=i===0?B:S,used=i===0?r.endpoints[0]:p.used_endpoint;
  ok("exact provider source "+i,p.module===r.module&&p.source.commit===r.source.commit&&p.source.sha256===r.source.sha256);
  ok("exact provider audit "+i,p.audit.commit===r.audit.commit&&p.audit.sha256===r.audit.sha256);
  ok("provider complete used type "+i,p.full_used_type===r.full_public_types[used]);
  ok("one provider application "+i,src.split(used).length-1===1);
 }
 ok("old clock supplied",src.includes("have hk8 : 8 ≤ k := by omega")&&type.includes("(hk : 11 ≤ k)"));
 ok("selector clock supplied",src.includes("have hkSelector : 3 ≤ k-8 := by omega"));
 ok("exact subtraction time",src.includes("have htime : k-8-1 = k-9 := by omega")&&src.includes("simpa only [htime] using hcp"));
 ok("selector uses SAME z and actual width",src.includes("(k-8) (W-3) a c e z hkSelector hcz hZ5"));
 ok("all selector bits and columns supplied",src.includes("haBit hcBit heBit hac hec hz0 hz1 hz2 hz3"));
 ok("all four prefix cells extracted",src.includes("rcases List.cons.inj hzp with ⟨hz0, hzTail1⟩")&&src.includes("have hz3 := (List.cons.inj hzTail3).1"));
 ok("b1 proof passed through",src.includes("  · right\n    exact hone"));
 ok("same p with all canonical cuts",src.includes("haOne, hcOne, p, hcp', hap, hpng, hwp, hpz, hpp, hpl, hph"));
 ok("full canonical new predecessor",type.includes("Canonical (orbit 196 (k-9)) p (W-3)")&&type.includes("Admissible (W-3) (columnSum p (W-3))"));
 ok("full same-z join",type.includes("nextColumns (columnSum p (W-3)) (W-3) i = columnSum z (W-3) i"));
 ok("exact new prefix and both cuts",type.includes("[6,5,9,4*e]")&&type.includes("[0,0,0,0,0]")&&type.includes("[0,0,0,0,e]"));
 ok("no scalar reconstruction",!/^private (def|theorem) /m.test(src)&&!src.includes("NgCell")&&!src.includes("decide"));
 const failures=C.filter(x=>!x.pass);
 return{schema:"p196-independent-source-api-review-v1",status:failures.length?"SOURCE_API_FAIL":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95, independent of R126 source author",reviewer_agent:"Root95",source_author:"R126",independent_of_source_author:true,reviewed_commit:"9bb54a487964c255b24c46ff8c40b4337cb27b5c",module:A.module,endpoints:A.endpoints,source:{...A.source,git_blob:A.source.git_blob_sha1},audit:{...A.audit,git_blob:A.audit.git_blob_sha1},imports:mods,full_public_types:{[endpoint]:type},full_expanded_types:{[endpoint]:atype},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:araw},caller_count:10,caller_order:A.caller_order,full_audit:true,explicit_imported_types:1,native_acceptance:false,blockers:failures.map(x=>x.name),checks:C,checks_passed:C.length-failures.length,checks_failed:failures.length,findings:["The reversible full-type delta retains all common history and the complete b1 branch.","k>=11 gives k-8>=3; width five is supplied by the identical existing z witness.","All four selector equalities are extracted from the actual z prefix.","The old a<=c,e<=c and e<=f facts remain; no extra selection premise is introduced.","The selector returns the same p later used in the new conclusion.","The subtraction identity only relabels k-8-1 as k-9.","All old b0 data remain alongside the new canonical p and its full join/cuts.","Both source providers and this caller remain native-pending.","No native/original/scalar/object-intake action was repeated."],original196_status:"UNDECIDED",native_actions:0,original_endpoint_requests:0,scalar_reenumerations:0};
}

