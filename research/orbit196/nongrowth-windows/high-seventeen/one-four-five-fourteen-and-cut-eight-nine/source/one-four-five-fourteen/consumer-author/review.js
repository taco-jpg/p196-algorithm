function reviewOneFourFiveFourteenConsumers(input){
 const{H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();const checks=[],findings=[];
 const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,ok:true});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" exact complete identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 for(const kind of["physical","canonical"]){
  const d=input.descriptions[kind],s=input.files[kind+"_source"].raw,a=input.files[kind+"_audit"].raw,ps=input.files[kind+"_parent_source"].raw,pa=input.files[kind+"_parent_audit"].raw;
  const add="\n"+d.declaration+"\n#print axioms "+d.endpoint+"\n",pre=d.imports.map(x=>"import "+x+"\n").join("");
  ck(kind+" exact imported prefix",s.startsWith(pre));ck(kind+" one appended declaration",s.split(add).length===2);
  ck(kind+" complete source inverse",s.slice(pre.length).replace(add,"")===ps);ck(kind+" complete old audit prefix",a.startsWith(pa));
  const z=U.signature(s,d.endpoint);ck(kind+" new full arity",z.names.length===d.arity);
  ck(kind+" fully applied audit",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact "+d.module+"."+d.endpoint+" "+z.names.join(" ")));
  for(const m of ps.matchAll(/^theorem\s+(\S+)/gm))ck(kind+" retained public "+m[1],U.signature(ps,m[1]).header===U.signature(s,m[1]).header);
 }
 const p=input.descriptions.physical.declaration,c=input.descriptions.canonical.declaration;
 ck("physical exact five/fourteen inlet",p.includes("hF13Cases : f 13=5 ∨ f 13=14"));
 ck("physical current D/A/E11/9/14",p.includes("hD13 : d 13=11")&&p.includes("hA13 : a 13=9")&&p.includes("hE13 : e 13=14"));
 ck("growing point precedes Q choice",p.indexOf("have hFront :=")<p.indexOf("have hQ13 : q 13=15"));
 ck("same growing19 applied",p.includes("HighSeventeenOneFourFiveFourteen.three_growing_five_fourteen_next_corridor\n      f a e d L 13 hf hA hE"));
 ck("same existing18 excludes competing Q13ten",p.includes("by_cases hTen : q 13=10")&&p.includes("NongrowingThreeZeroBacksSmall.nongrowing_three_zero_backs_small\n          d u r N 14 hD hU hR"));
 ck("contradiction D14<=1 versus>=9",p.includes("hD14Small : d 14≤1 := hSmall.1")&&p.includes("hD14Lower : 9≤d 14 := hFront.1"));
 ck("same future29 applied at14",p.includes("HighSeventeenOneFourFiveFourteen.after_fifteen_nine_twelve_thirteen\n      d u r q s v N 14 hD hU hR hQ hS hV"));
 ck("new exact incoming low100111",p.includes("carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧\n      carry q 14=1 ∧ carry s 14=1 ∧ carry v 14=1"));
 ck("new exact incoming back10100",p.includes("backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1"));
 ck("strict width internal",p.includes("have hRoom15 : 15≤L")&&p.includes("L-1-6=7")&&p.includes("rw [hIndex,hF6Value,hF7] at hSym"));
 ck("conclusion-side D choices used",p.includes("have hD14Options : d 14=12 ∨ d 14=13")&&p.includes("hFront.2.2.2.2.2.2.2.2.2 hD14Options"));
 const pt=input.files.point_source.raw,base=U.signature(pt,"three_growing_five_fourteen_next_corridor").returnType;
 ck("front projection e offset",T.at(base,[2,2,2,2,1]).replace(/\s/g,"")==="e(i+1)=a(i+1)+9");
 ck("front projection D offset",T.at(base,[2,1]).replace(/\s/g,"")==="a(i+1)+5=d(i+1)");
 ck("canonical exact intended inlet",c.includes("(columnSum f W 13=5 ∨ columnSum f W 13=14)"));
 ck("canonical exact intended output",c.includes("columnSum f W 14=2 ∨ columnSum f W 14=3 ∨\n      columnSum f W 14=11 ∨ columnSum f W 14=12"));
 ck("canonical same physical full12 application",c.includes("high_seventeen_one_five_fourteen_next_candidates\n      ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11 hF12 hF13"));
 for(const n of[7,8,10,11,13])ck("canonical same guard"+n,c.includes("hGuards "+n+" (by omega)"));
 ck("no new canonical guard14/15",!c.includes("hGuards 14")&&!c.includes("hGuards 15"));
 ck("final F choices projection",c.includes("exact hPorts.2.1"));
 const can=input.files.canonical_source.raw;
 for(const m of can.matchAll(/^theorem\s+(\S+)/gm))ck("canonical full7 "+m[1],U.signature(can,m[1]).names.length===7);
 const delta=JSON.parse(input.files.correction.raw),r0=input.files.canonical_r0.raw;
 let repaired=r0,inverse=can;for(const d of delta.changes)repaired=repaired.replace(d.before,d.after);for(const d of delta.changes.slice().reverse())inverse=inverse.replace(d.after,d.before);
 ck("complete construction R0 forward",repaired===can);ck("complete construction R0 inverse",inverse===r0);
 ck("no native failure invented",delta.native_failure===false);
 findings.push("New physical12 retains the complete fce3 parent and existing five guard inputs7/8/10/11/13.");
 findings.push("Current F13five/fourteen selects D/A/E13=11/9/14 in the SAME retained row history.");
 findings.push("New growing19 gives D14>=9 before any D14-choice assumption.");
 findings.push("Existing Support185 full18 gives D14<=1 in the competing Q13ten row; this forces Q13fifteen.");
 findings.push("New forward29 then gives D14twelve/thirteen with complete carry profiles.");
 findings.push("The growing19 conclusion-side implication gives F14two/three/eleven/twelve and all returned A/E/D correlations.");
 findings.push("Canonical original7 remains exact, with internal width15 and no new guard14.");
 findings.push("One initial mechanical canonical statement substitution was corrected before author review/native execution; complete R0 source/audit/input and inverse remain preserved.");
 findings.push("No duplicate generic small-bound lemma, old producer replay, native execution or whole P196 conclusion.");
 return{schema:"p196-one-four-five-fourteen-consumer-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,physical:input.files.physical_source.pin,canonical:input.files.canonical_source.pin,external18:input.files.small_source.pin,native:0};
}