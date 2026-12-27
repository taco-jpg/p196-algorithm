function verifyOriginal88FirstZeroProfilePeer(I){
 const A=JSON.parse(I.author_input_text),X=JSON.parse(I.author_index_text),U=Function(A.utility_factory)(),P=Function(A.parser+"\nreturn {maskComments,lex,declaration,parseExpression,flattenRight};")();
 const ckList=[],ck=(name,ok)=>ckList.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s)),pin=(s,p)=>id(s).computed_git_blob===p;
 const f=Object.fromEntries(A.files.map(x=>[x.role,x])),api=JSON.parse(f.api.body),cl=JSON.parse(f.closure.body),ct=JSON.parse(f.contract.body),src=f.source.body,audit=f.audit.body;
 const ns="P196.Actual196NongrowthAdjacency.",name="original88_retained_oldest_first_zero_profile",parentModule=ns+"ZeroGapOriginal88OldestIncomingBitsZero",parentName="original88_retained_oldest_incoming_bits_zero",parent=A.sources[parentModule],d=P.declaration(src,name),pd=P.declaration(parent,parentName),proof=d.proof;
 const imports=s=>[...P.maskComments(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),norm=s=>P.lex(s).map(x=>x.v).join(" ");
 ck("whole author input exact",pin(I.author_input_text,"4db3183f0bd14699058f90fe353b22e9d37cea89"));
 ck("whole author index exact",pin(I.author_index_text,"aac7b652a627cb0e0d8c3e55fd8315879a395150"));
 ck("whole author verifier exact",pin(I.author_verifier_text,"f0b32e327b17e2121799709dd28ea4d4a3a1e6db"));
 ck("whole author checks exact",pin(I.author_checks_text,"6aa621f22747b2066ad4ffe09e54c8a1d1274e0d"));
 ck("whole author review exact",pin(I.author_review_text,"bc01b8ba2e984b6261adb04cecfcb525ea16228d"));
 ck("selected full actual source",pin(src,"2223b362e1f991ccdac5739ddadc6d3596aa68c7"));
 ck("selected full18 audit",pin(audit,"79e959090ee01fabfb14409a3b62d0b4f73a77f0"));
 ck("retained185 source exact",pin(parent,"536afceb0c9f9c6f2551b8084b217c74e6e27f07"));
 for(const z of A.files){const h=id(z.body);ck("full file identity "+z.role,h.bytes===z.bytes&&h.sha256===z.sha256&&h.computed_git_blob===z.git_blob);}
 const expectedNames=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
 ck("exact eighteen caller names",eq(d.arguments.map(z=>z.name),expectedNames));
 ck("every original caller type literal",eq(d.arguments,pd.arguments)&&d.arguments.length===18);
 ck("whole caller prefix only theorem name differs",d.prefix.replace(name,"PUBLIC_NAME")===pd.prefix.replace(parentName,"PUBLIC_NAME"));
 ck("no new time or predecessor caller",d.arguments.every(a=>!["r","R","s","S","hLate","hUSix","hBadHead"].includes(a.name)));
 ck("original row-prefix and selected guard remain",d.arguments.find(a=>a.name==="hPrefix").type==="wordPrefix (columnSum x13 ((K-1)-1)) 6 =\n      [10,4,4,12,2+9*e13,8+9*f13]"&&d.arguments.find(a=>a.name==="hwOne").type==="w17c = 1");
 ck("same parent invoked once with every caller",proof.split(parentModule+"."+parentName).length===2&&proof.includes(parentModule+"."+parentName+"\n      "+expectedNames.join(" ")));
 const before=P.flattenRight(P.parseExpression(pd.result).root,"∧"),after=P.flattenRight(P.parseExpression(d.result).root,"∧");
 ck("four outer result bundles",before.length===4&&after.length===4);
 for(let k=0;k<3;k++)ck("literal retained outer bundle "+k,before[k].raw===after[k].raw);
 function fields(n,out=[]){
  if(n.kind==="∃"){for(const group of n.binder.match(/\([^()]*\)/g)||[n.binder]){const text=group.replace(/^\(/,"").replace(/\)$/,""),at=text.indexOf(":");if(at<0)throw Error("Untyped result witness");for(const name of text.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:text.slice(at+1).trim()});}return fields(n.body,out);}
  if(n.kind==="∧"){out.push({kind:"fact",raw:n.left.raw});return fields(n.right,out);}
  out.push({kind:"fact",raw:n.raw});return out;
 }
 const old=fields(before[3]),now=fields(after[3]),labels=old.map((x,i)=>x.kind==="witness"?x.name:"hRetained"+String(i).padStart(3,"0"));
 ck("185 retained and188 selected terms",old.length===185&&now.length===188);
 for(let i=0;i<185;i++)ck("same ordered result term "+i,eq(old[i],now[i]));
 ck("all sixteen witnesses literal",eq(old.filter(x=>x.kind==="witness"),now.filter(x=>x.kind==="witness"))&&now.filter(x=>x.kind==="witness").length===16);
 ck("169 old facts and172 selected facts",old.filter(x=>x.kind==="fact").length===169&&now.filter(x=>x.kind==="fact").length===172);
 ck("complete metadata term maps",eq(old,api.old_fourth_terms)&&eq(now,api.new_fourth_terms));
 const destruct=proof.match(/obtain ⟨([^⟨⟩]+)⟩ := hSelected/),last=proof.match(/exact ⟨hPrior, hAge, hFirst, ([^⟨⟩]+)⟩$/);
 ck("all185 original tuple bindings extracted",!!destruct&&eq(destruct[1].split(",").map(x=>x.trim()),labels));
 ck("same185 tuple bindings returned in order",!!last&&eq(last[1].split(",").map(x=>x.trim()),[...labels,"hUSeven","hULowEight","hUHighEight"]));
 const additions=[
 "[columnSum u U 0,columnSum u U 1,columnSum u U 2,columnSum u U 3,columnSum u U 4,columnSum u U 5,columnSum u U 6] = [5,2,3,12,4,9,4]",
 "[carry (columnSum u U) 0,carry (columnSum u U) 1,carry (columnSum u U) 2,carry (columnSum u U) 3,carry (columnSum u U) 4,carry (columnSum u U) 5,carry (columnSum u U) 6,carry (columnSum u U) 7] = [0,0,0,0,1,0,0,0]",
 "[carry (columnSum u U) U,carry (columnSum u U) (U-1),carry (columnSum u U) (U-2),carry (columnSum u U) (U-3),carry (columnSum u U) (U-4),carry (columnSum u U) (U-5),carry (columnSum u U) (U-6),carry (columnSum u U) (U-7)] = [0,0,0,1,0,0,0,1]"];
 for(let j=0;j<3;j++)ck("complete additional physical list "+j,now[185+j].kind==="fact"&&norm(now[185+j].raw)===norm(additions[j]));
 const physical={
 158:"110 ≤ t",163:"Canonical (orbit 196 (t-22)) u U",164:"Admissible U (columnSum u U)",167:"23 ≤ U",
 172:"FreeBitEarlierSevenCellProfile (columnSum u U) U a b",175:"Canonical (orbit 196 (t-23)) z Z",
 176:"Admissible Z (columnSum z Z)",177:"nextWidth (columnSum z Z) Z = U",
 178:"∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j",
 180:"Z = U",183:"a = 0",184:"b = 0"};
 for(const[k,type]of Object.entries(physical))ck("bound inherited premise "+k,old[Number(k)].raw===type);
 ck("late time inherited internally",proof.includes("have hLate : 110 ≤ t := hRetained158"));
 ck("u room derived from old23",proof.includes("have hUSix : 6 ≤ U := Nat.le_trans (by decide) hRetained167"));
 ck("bad prefix introduced only in contradiction",proof.includes("have hBad : [columnSum u U 0,columnSum u U 1,columnSum u U 2,\n      columnSum u U 3,columnSum u U 4,columnSum u U 5] = [5,2,3,12,9,8] → False := by\n    intro hBadHead"));
 ck("same retained z-to-u full9 transport",proof.includes("five_two_three_twelve_nine_eight_incoming_profile\n      (columnSum z Z) (columnSum u U) Z U\n      hRetained176 hRetained177 hRetained178 hUSix hBadHead"));
 ck("complete z profile destructured",proof.includes("obtain ⟨hZSix,hZU,hzNG,hZCoefficients,hZLow,hZHigh⟩ := hZAll"));

 ck("actual r clock derived under inherited110",proof.includes("have hTimeR : (t-24)+1 = t-23 := by omega")&&proof.includes("(LychrelCertificates.orbit_add 196 (t-24) 1).symm")&&proof.includes("simpa only [hTimeR] using h"));
 ck("same retained z canonical transports to step r",proof.includes("have hzStep : Canonical (step (orbit 196 (t-24))) z Z := by\n      rw [hStepR]\n      exact hRetained175"));
 ck("genuine actual r predecessor has full canonical witness",proof.includes("obtain ⟨r, R, hrCan, hrAdm, hrWidth, hzr⟩ :=\n      canonical_step_pair_predecessor (orbit 196 (t-24)) z Z\n        (DecimalDigits.orbit_positive 196 (by decide) (t-24)) hzStep"));
 ck("r join is full same finite edge in correct direction",proof.includes("have hrJoin : ∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j := by\n      intro j hj\n      exact (hzr j hj).symm"));
 ck("second full9 transport receives actual r and retained z",proof.includes("two_eleven_one_six_four_fourteen_incoming_profile\n      (columnSum r R) (columnSum z Z) R Z\n      hrAdm hrWidth hrJoin hZSix hZCoefficients"));
 ck("second full profile returned intact",proof.includes("obtain ⟨hRSix,hRZ,hrNG,hRCoefficients,hRLow,hRHigh⟩ := hRAll"));
 ck("actual s clock derived under inherited110",proof.includes("have hTimeS : (t-25)+1 = t-24 := by omega")&&proof.includes("(LychrelCertificates.orbit_add 196 (t-25) 1).symm"));
 ck("genuine actual s predecessor uses same r witness",proof.includes("obtain ⟨s, S, hsCan, hsAdm, hsWidth, hrs⟩ :=\n      canonical_step_pair_predecessor (orbit 196 (t-25)) r R\n        (DecimalDigits.orbit_positive 196 (by decide) (t-25)) hrStep"));
 ck("s join is full same physical finite edge",proof.includes("have hsJoin : ∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j := by\n      intro j hj\n      exact (hrs j hj).symm"));
 ck("two nongrowing widths inherit room23",proof.includes("have hZLarge : 23 ≤ Z := by omega\n    have hRLarge : 23 ≤ R := by omega"));
 ck("s room6 derived from nextWidth cap not added premise",proof.includes("have hSSix : 6 ≤ S := by\n      have hCap : nextWidth (columnSum s S) S ≤ S+1 := by\n        unfold nextWidth\n        split <;> omega\n      omega"));
 const rValues=[1,5,10,12,11,16];
 for(let j=0;j<6;j++){
  ck("exact r coefficient projection "+j,proof.includes("have hr"+j+" : columnSum r R "+j+" = "+rValues[j]+" :=\n      congrArg (fun xs : List Nat => xs.getD "+j+" 0) hRCoefficients"));
  ck("same actual s output coefficient "+j,proof.includes("have hsOut"+j+" : nextColumns (columnSum s S) S "+j+" = "+rValues[j]+" :=\n      (hsJoin "+j+" (by omega)).trans hr"+j));
 }
 ck("complete full10 exclusion call with all six actual emissions",proof.includes("exact one_five_ten_twelve_eleven_sixteen_false\n      (columnSum s S) S hsAdm hSSix hsOut0 hsOut1 hsOut2 hsOut3 hsOut4 hsOut5"));
 ck("no extra actual r or s witness replaces original tuple",!now.some(z=>z.kind==="witness"&&["r","R","s","S"].includes(z.name)));
 const byHash={};for(const [m,s]of Object.entries(A.sources))byHash[id(s).computed_git_blob]=m;
 const donor=A.sources[byHash["9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"]],helper=P.declaration(src,"canonical_step_pair_predecessor"),helperDonor=P.declaration(donor,"canonical_step_pair_predecessor");
 ck("canonical helper entire literal donor body",helper.body===helperDonor.body&&helper.body===api.canonical_helper_copy.body&&api.canonical_helper_copy.literal===true);
 ck("helper retains actual numeric canonical and full finite pair join",helper.arguments.length===5&&helper.result.includes("Canonical n a V")&&helper.result.includes("Admissible V (columnSum a V)")&&helper.result.includes("nextWidth (columnSum a V) V = L")&&helper.result.includes("∀ i, i < L"));
 ck("canonical helper stays private in this source",helper.body.startsWith("private theorem"));
 const mainProjectImports=[parentModule,ns+"ZeroGapFiveTwoThreeTwelveNineEightIncoming",ns+"ZeroGapTwoElevenOneSixFourFourteenIncoming",ns+"ZeroGapOneFiveTenTwelveElevenSixthBound"];
 ck("four exact direct imports",eq(imports(src),mainProjectImports));
 const supplierSpecs=[
  ["885a898e14b1b7fcb0216c70e3da2270712c9441","five_two_three_twelve_nine_eight_incoming_profile",9,"first"],
  ["b3dc800b43479836f22c9e1a799883470613d0b1","two_eleven_one_six_four_fourteen_incoming_profile",9,"second"],
  ["6d712fe9a494cf1abfe7fff765ea0a2f09a6e005","one_five_ten_twelve_eleven_sixteen_false",10,"bound"]];
 for(const [sha,name,arity,key]of supplierSpecs){const s=A.sources[byHash[sha]],z=P.declaration(s,name);ck("selected reviewed supplier source "+key,pin(s,sha));ck("complete supplier arity "+key,z.arguments.length===arity);ck("supplier audit applies exact complete theorem "+key,A.supplier_audits[key].includes(name)&&A.supplier_audits[key].includes(z.arguments.map(x=>x.name).join(" ")));}
 ck("parent supplier audit literal identity",pin(A.supplier_audits.parent,"39f7e5d17fe5147735391a85c92286492e64a19b"));
 ck("normalized first audit literal identity",pin(A.supplier_audits.first,"ca1ecaa46d6d060ce5df688f0ce76f1740fce97a"));
 ck("normalized second audit literal identity",pin(A.supplier_audits.second,"27a78e218a666aaa4998285c69a3cebdf6a6e822"));
 ck("sixth bound audit literal identity",pin(A.supplier_audits.bound,"fb3b900e905d634ca069bfc0bc3856efd1e5b170"));
 const profileSource=A.sources[byHash["06e14a58accf6654e54a5b02b28f4517b761e0b5"]],pr=P.declaration(profileSource,"FreeBitEarlierSevenCellProfile","def");
 const profileExpr=pr.body.slice(pr.body.indexOf(":=")+2).trim(),arms=P.flattenRight(P.parseExpression(profileExpr).root,"∨");
 ck("complete exact six-arm existing profile",arms.length===6);
 const expectedCoefficients=[[5,2,3,12,4,9,4],[5,2,3,12,9,8,9],[5,2,3,12,9,8,14],[5,6,13,11,14,8,9],[5,6,13,11,14,8,14],[5,6,18,1,14,18,14]];
 const expectedBits=[[0,0],[0,0],[0,0],[1,0],[1,0],[1,1]];
 for(let j=0;j<6;j++){const terms=P.flattenRight(arms[j],"∧");ck("existing correlated branch "+j,terms.length===5&&norm(terms[0].raw)===norm("a="+expectedBits[j][0])&&norm(terms[1].raw)===norm("b="+expectedBits[j][1])&&norm(terms[2].raw).endsWith(norm("=["+expectedCoefficients[j].join(",")+"]")));if(j===0){ck("surviving complete low cuts",norm(terms[3].raw).endsWith(norm("=[0,0,0,0,1,0,0,0]")));ck("surviving complete high cuts",norm(terms[4].raw).endsWith(norm("=[0,0,0,1,0,0,0,1]")));}}
 ck("no branch discarded before exact six-way split",proof.includes("rcases hProfiles with hA | hB | hC | hD | hE | hF"));
 ck("surviving first branch returns entire physical data",proof.includes("· exact hA.2.2"));
 ck("both fifth alternatives rejected with same first-six contradiction",(proof.match(/congrArg \(fun xs : List Nat => xs.take 6\) hCoefficients/g)||[]).length===2&&(proof.match(/exact False.elim \(hBad hBadHead\)/g)||[]).length===2);
 ck("all a1 branches contradict retained a0 only",["D","E","F"].every(x=>proof.includes("have hOne := h"+x+".1\n      omega"))&&old[183].raw==="a = 0");
 ck("full source public header equals API literally",d.header===api.endpoint.full_header&&d.result===api.endpoint.result&&eq(d.arguments,api.endpoint.arguments));
 ck("full audit example derived only by public name substitution",api.endpoint.full_example_header===d.header.replace("theorem "+name,"example"));
 ck("full18 imported audit retains entire result",audit.includes(api.endpoint.full_example_header+" :=\n  "+name+"\n    "+expectedNames.join(" ")));
 ck("full18 audit imports only current module",eq(imports(audit),[api.endpoint.module]));
 ck("both explicit axiom prints name exact endpoint",src.includes("#print axioms "+name)&&audit.includes("#print axioms "+api.endpoint.qualified_name));
 const clean=P.maskComments(src);
 ck("source flags exactly retained from parent",eq([...src.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 ck("no sorry axiom unsafe native_decide or new declarations",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean)&&[...clean.matchAll(/^(?:private )?theorem /gm)].length===2);
 ck("comments and expression delimiters balanced",!!P.maskComments(src)&&!!P.parseExpression(d.result));
 ck("complete graph52 and77 includes literal current source",cl.nodes===52&&cl.edges===77&&Object.keys(A.sources).length===52&&cl.rows.length===52&&cl.project_edges.length===77);
 const graphRows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
 for(const row of cl.rows){const s=A.sources[row.module],h=id(s);ck("closure whole source "+row.module,h.bytes===row.bytes&&h.sha256===row.sha256&&h.computed_git_blob===row.computed_git_blob);ck("closure exact direct imports "+row.module,eq(imports(s),row.imports));for(const to of row.imports.filter(i=>i!=="Std"))edges.push({from:row.module,to});}
 const sortedEdges=x=>x.map(e=>e.from+"\n"+e.to).sort();
 ck("no hidden project import outside exact closure",eq(sortedEdges(edges),sortedEdges(cl.project_edges))&&edges.every(e=>graphRows.has(e.to)));
 const reached=new Set(),visit=m=>{if(reached.has(m))return;reached.add(m);for(const t of graphRows.get(m).imports.filter(x=>x!=="Std"))visit(t);};visit(api.endpoint.module);
 ck("recursive closure has no unrelated or missing node",reached.size===52);
 const topo=new Map(cl.topological_modules.map((m,i)=>[m,i]));
 ck("complete dependency-first order",topo.size===52&&edges.every(e=>topo.get(e.to)<topo.get(e.from)));
 ck("historical f2aad is not silently selected",cl.rows.some(r=>r.computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492")&&!cl.rows.some(r=>r.computed_git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"));
 ck("known pending retained-donor source is identified, not accepted",cl.rows.some(r=>r.computed_git_blob==="85e756170d855889076d8d7137ebfc0e48f68d35")&&cl.rows.every(r=>r.native_authority==="NOT_ASSERTED_BY_THIS_PACKET")&&cl.object_admission===null);
 const pairs=[...A.inverse.creation_pairs,...A.inverse.correspondence_pairs];
 ck("eight full pairs and eight exact stages",pairs.length===8&&pairs.reduce((n,p)=>n+p.stages.length,0)===8);
 for(const p of pairs){ck("pair full before identity "+p.name,eq(id(p.before),p.before_identity));ck("pair full after identity "+p.name,eq(id(p.after),p.after_identity));let t=p.before;
  for(const s of p.stages){ck("forward exact span "+p.name,t.slice(s.offset,s.offset+s.deleted.length)===s.deleted);t=t.slice(0,s.offset)+s.inserted+t.slice(s.offset+s.deleted.length);}ck("complete forward output "+p.name,t===p.after);
  for(const s of [...p.stages].reverse()){ck("inverse exact span "+p.name,t.slice(s.offset,s.offset+s.inserted.length)===s.inserted);t=t.slice(0,s.offset)+s.deleted+t.slice(s.offset+s.inserted.length);}ck("complete inverse output "+p.name,t===p.before);
 }
 for(const p of A.inverse.creation_pairs)ck("creation resolves selected full file "+p.name,p.before===""&&p.after===f[p.name].body&&p.path===f[p.name].path);
 const cp=Object.fromEntries(A.inverse.correspondence_pairs.map(p=>[p.name,p]));
 ck("correspondence complete old and new caller",cp.unchangedOriginal18Caller.before===pd.prefix&&cp.unchangedOriginal18Caller.after===d.prefix);
 ck("correspondence complete fourth result",cp.same185TermsPlusThreeCompleteLists.before===before[3].raw&&cp.same185TermsPlusThreeCompleteLists.after===after[3].raw);
 ck("correspondence complete source and audit headers",cp.fullImportedHeader.before===d.header&&cp.fullImportedHeader.after===api.endpoint.full_example_header);
 ck("full inverse identity",pin(JSON.stringify(A.inverse,null,2)+"\n","f63b929cb81c370db4962c4e2e36589659cd7f9d"));
 for(const [k,sha]of [["parent_peer","36e03b6c71058c335a5323ca7e39f4042360fa23"],["transport_peer","27f0fcbcd8d887bde6e7bc21dd72e8699bfb4a6e"],["bound_peer","e8713b43b81c52f150672ff8022a5b852a8c0994"]])ck("reused complete sealed peer "+k,pin(I[k+"_text"],sha));
 ck("author600 previously reproduced exactly once",I.author_reproduction.executions===1&&I.author_reproduction.status==="EXACT"&&I.author_reproduction.passed===600&&I.author_reproduction.total===600&&I.author_reproduction.inherited_supplier_reproofs===0&&I.author_reproduced_text===I.author_checks_text);
 ck("no automatic global or native authority",X.native_execution===null&&X.runtime_admission===null&&X.base===null&&ct.native_execution===null&&ct.runtime_admission===null&&X.old_packets_changed===false);
 const failed=ckList.filter(x=>!x.passed);
 return {schema:"p196-original88-first-zero-profile-independent-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",passed:ckList.length-failed.length,total:ckList.length,failed,checks:ckList,scope:api.scope,author_reproduction:{passed:600,executions:1,byte_exact:true},source_changes:0,supplier_reproofs:0,orbit_or_scalar_enumeration:0,native_execution:false,provider_requests:0,limitations:["Complete immutable source/API/type and composition review, not Lean elaboration.","Selected historical RetainedDonorFifth85e756 is known failing in native302; this source-only closure requires an explicit repaired dependency overlay before a future gate.","Original18 guard and every selected caller remain literal; no global exclusion or existence claim."]};
}
