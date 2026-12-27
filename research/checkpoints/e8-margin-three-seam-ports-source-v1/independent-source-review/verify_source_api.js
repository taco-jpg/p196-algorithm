function verifyMarginThreeSeamSource(I,H,G){
 const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const S=I.source.text,A=I.api.json,D=I.dependencies.json,P=I.packet.json;
 const get=p=>{const a=I.artifacts[p.git_blob];if(!a)throw Error("Missing text "+p.git_blob);return a;};
 function mask(t){const a=t.split("");let c=0,s=false;for(let i=0;i<t.length;i++){if(c){if(t.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";c++;i++;}else if(t.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";c--;i++;}else if(t[i]!=="\n")a[i]=" ";continue;}if(s){if(t[i]==="\\"){a[i]=" ";if(i+1<t.length){a[++i]=" ";}}else{if(t[i]!=="\n")a[i]=" ";if(t[i]==='"')s=false;}continue;}if(t.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";c=1;i++;continue;}if(t.slice(i,i+2)==="--"){while(i<t.length&&t[i]!=="\n")a[i++]=" ";i--;continue;}if(t[i]==='"'){a[i]=" ";s=true;}}if(c||s)throw Error("Unclosed lexical item");return a.join("");}
 function hdrs(t){const m=mask(t),rows=[...m.matchAll(/^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_'.]+)/gm)];return rows.map(x=>{let depth=0,end=-1;for(let i=x.index;i<m.length;i++){if("([{".includes(m[i]))depth++;else if(")]}".includes(m[i]))depth--;if(depth===0&&m.slice(i,i+2)===":="){end=i;break;}}if(end<0)throw Error("No header marker "+x[1]);return{name:x[1],header:t.slice(x.index,end).trimEnd()};});}
 const M=mask(S);
 ck("target:exact-full-source",eq(G.textPin(S),A.source)&&eq(I.source.pin,P.targets[0].source));
 ck("target:three-endpoints-only",A.public_types.length===3&&A.declarations.length===3&&A.private_aliases.length===3);
 ck("target:imports",eq([...M.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),A.imports)&&eq(A.imports,D.target.imports));
 ck("target:sole-namespace",eq([...M.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]),[A.namespace])&&eq([...M.matchAll(/^end\s+(\S+)/gm)].map(x=>x[1]),[A.namespace]));
 ck("target:options",eq([...M.matchAll(/^set_option [^\n]+/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 ck("target:no-placeholder-or-new-axiom",!/\b(sorry|admit|native_decide|implemented_by)\b/.test(M)&&!/^\s*(axiom|constant)\b/m.test(M));
 ck("target:all-declarations-enumerated",eq(hdrs(S).map(x=>x.name),A.declarations.map(x=>x.name)));
 ck("target:all-macros-enumerated",eq([...S.matchAll(/^macro "([^"]+)"/gm)].map(x=>x[1]),A.private_aliases.map(x=>x.name)));
 const prints=[...M.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].startsWith(A.namespace+".")?x[1]:A.namespace+"."+x[1]);
 ck("target:complete-ordered-prints",eq(prints,A.printed_endpoints)&&eq(prints,P.targets[0].endpoints)&&new Set(prints).size===3);
 function decl(d,t,label){
  ck(label+":complete-header",t.slice(d.start_utf16,d.type_end_utf16)===d.header);
  ck(label+":complete-definition",t.slice(d.start_utf16,d.end_utf16)===d.definition);
  ck(label+":header-pin",eq(G.textPin(d.header),d.header_pin));
  ck(label+":definition-pin",eq(G.textPin(d.definition),d.definition_pin));
  ck(label+":body-marker",t.slice(d.type_end_utf16).trimStart().startsWith(":="));
 }
 for(const d of A.declarations)decl(d,S,"own:"+d.name);
 for(const p of A.public_types){const d=A.declarations.find(x=>A.namespace+"."+x.name===p.name);ck("public:"+p.name,!!d&&p.header===d.header&&eq(p.header_pin,d.header_pin));}
 for(const f of A.supplier_source_files){const r=get(f.pin);ck("supplier-body:"+f.role,eq(G.textPin(r.text),f.pin));}
 for(const d of A.complete_supplier_declarations){const r=get(d.source);decl(d,r.text,"supplier:"+d.role+":"+d.name);}
 for(const m of A.private_aliases){ck("macro:"+m.name+":full-source-slice",S.slice(m.start_utf16,m.end_utf16)===m.definition&&eq(G.textPin(m.definition),m.definition_pin));const d=m.supplier;ck("macro:"+m.name+":private-qualified-binding",d.private===true&&m.definition.includes("`"+d.qualified_name)&&m.definition.includes("Lean.mkPrivateNameCore"));decl(d,get(d.source).text,"macro-supplier:"+m.name);}
 for(const m of A.inherited_private_aliases){const t=get(m.source).text;ck("inherited:"+m.name+":full-source-slice",t.slice(m.start_utf16,m.end_utf16)===m.definition&&eq(G.textPin(m.definition),m.definition_pin));ck("inherited:"+m.name+":exact-qualified-target",m.definition.includes("`"+m.supplier.qualified_name));decl(m.supplier,get(m.supplier.source).text,"inherited-supplier:"+m.name);}
 ck("suppliers:32-plus-three-macro-and-seven-inherited",A.complete_supplier_declarations.length===32&&A.inherited_private_aliases.length===7);
 ck("context:100-original-plus-crop",D.original_count===100&&D.accepted_dependency_count===101&&Object.keys(D.original622_records).length===100);
 for(const [name,r]of Object.entries(D.original622_records)){ck("original-record:"+name,eq(r,I.original622.json[name]));ck("current-crop-record:"+name,eq(r,I.crop_map.json[name]));}
 const cropName="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 ck("crop:exact-complete-record",eq(D.separate_crop.complete_record,I.crop_map.json[cropName])&&eq(D.separate_crop.complete_record,I.crop_records.json.records[cropName]));
 ck("crop:only-separate-accepted-provider",eq(D.separately_accepted_modules,[cropName]));
 ck("crop:source-object-authority",D.separate_crop.source.sha256===I.crop_map.json[cropName].source_sha256&&D.separate_crop.object.sha256===I.crop_map.json[cropName].object_sha256);
 const imports=t=>[...mask(t).matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const graphs={};for(const[n,r]of Object.entries(D.original622_records))graphs[n]=r.imports;
 graphs[cropName]=D.separate_crop.complete_record.imports;
 for(const p of D.pending_suppliers){graphs[p.module]=p.imports;ck("pending:"+p.module+":imports",eq(imports(get(p.source).text),p.imports));}
 graphs[D.target.module]=imports(S);
 const reached=new Set(),visiting=new Set();function visit(n){if(reached.has(n))return;if(visiting.has(n))throw Error("Dependency cycle "+n);if(!graphs[n])throw Error("Missing dependency "+n);visiting.add(n);for(const x of graphs[n])if(x.startsWith("P196."))visit(x);visiting.delete(n);reached.add(n);}visit(D.target.module);
 ck("closure:exact-105",reached.size===105&&D.logical_count===105&&eq([...reached].sort(),Object.keys(D.logical_modules).sort())&&eq([...reached].sort(),[...D.logical_order].sort()));
 const pos=new Map(D.logical_order.map((x,i)=>[x,i]));for(const[n,imps]of Object.entries(graphs))for(const x of imps)if(x.startsWith("P196."))ck("closure-edge:"+n+"->"+x,pos.get(x)<pos.get(n)&&eq(D.logical_modules[n].imports,imps));
 ck("closure:pending-three-no-companion",D.pending_provider_count===3&&D.new_target_count===1&&!reached.has(P.targets[1].module));
 ck("closure:no-runtime-union",D.runtime_input_map===null&&D.accepted_object_union_created===false&&P.runtime_input_map===null);
 const length=A.complete_supplier_declarations.find(x=>x.name==="full_length");
 ck("current-left:exact-length-body",I.current_left.text.includes(length.definition));
 ck("current-left:all-declaration-headers-preserved",eq(hdrs(I.historical_left.text),hdrs(I.current_left.text)));
 ck("current-left:imports-preserved",eq(imports(I.historical_left.text),imports(I.current_left.text)));
 ck("current-left:closed-genuine-source-binding",I.left_review.json.source.git_blob===I.current_left.pin.git_blob&&I.left_review.json.status==="PASS_MINIMAL_SOURCE_REPAIR_UNCOMPILED");
 ck("current-left:history-not-silently-replaced",D.pending_suppliers[0].source.git_blob===I.historical_left.pin.git_blob&&D.source_history_qualification.includes("LEFT3ca"));
 const textByName=Object.fromEntries(A.complete_supplier_declarations.map(x=>[x.name,x.definition]));
 ck("literal:word-seven",textByName.eightOdd==="def eightOdd : List Nat := [10,7,12,13,11,5,7,4]"&&textByName.shift.includes("(10*phase t/76)%8")&&textByName.phase.includes("t%304"));
 ck("literal:phase-seven-low-input-zero",textByName.lowIn.includes("[0,1,0,1,1,1,0,0]")&&textByName.rightFrame.includes("lowIn := cL"));
 ck("literal:fullRow-prefix-independent-of-R",textByName.fullRow.includes("word u++periodicRow (304*k) R u"));
 const frows=textByName.frames.split("\n").filter(x=>x.trim().startsWith("{ lowIn :="));
 ck("literal:phase-seven-crop",frows.length===76&&frows[7].includes("targetLeft := [17]")&&textByName.rightFrame.includes("targetLeft := List.replicate f.targetLeft.length vPrev"));
 ck("literal:phase-seven-low-rfl-source",S.includes("have low7 : L 7 8=0 := rfl"));
 ck("actual:explicit-low-row",S.includes("existingSeamHeadLowSucc (fullRow k R 7)"));
 ck("actual:explicit-high-row",S.includes("existingSeamHeadHighSucc (fullRow k R 7)"));
 ck("actual:current-only-margin",S.includes("(hj : j<8+(R 0).length)")&&textByName.low_succ.includes("(hj : j<Q.length)")&&textByName.high_succ.includes("(hj : j<Q.length)"));
 ck("actual:crop-seven-index12-to11",S.includes("existingMarginThreeSevenCell k R hk h 12")&&S.includes("change A 8 11=(A 7 12+L 7 12)%10+(A 7 12+H 7 13)%10"));
 ck("actual:same-end-pair",S.includes("have end_pair : L 7 12=0 ∧ H 7 13=0"));
 ck("actual:same-synchronization",S.includes("have sync : L 7 11=H 7 10 := low_exit.trans high_exit.symm"));
 ck("actual:all-three-conclusions-from-same-frame",S.includes("exact ⟨ypos,y8,high_bit 10,low10,high11,sync,cut_bound,first,second,third⟩"));
 ck("scope:standalone-three-endpoints",A.public_types.every(x=>!x.header.includes("hrun"))&&A.scope.width_first_endpoint===2&&A.scope.width_correlated_and_parity===5);
 for(const r of I.full_readbacks)ck("author-readback:"+r.role,!!get(r.pin).full_readback&&eq(get(r.pin).pin,r.pin));
 ck("author:33-complete-payloads",I.full_readbacks.length===33&&I.full_readbacks.reduce((s,x)=>s+x.pin.bytes,0)===1543055);
 return{schema:"p196.margin-three-seam-ports-independent-source-api-dependency-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,logical_modules:[...reached],current_left_interface:{historical:I.historical_left.pin,current:I.current_left.pin,source_review:I.left_review.pin},semantic_target_only:D.target.module,companion_scope:"Complete author bytes verified; no companion theorem review is claimed."};
}
