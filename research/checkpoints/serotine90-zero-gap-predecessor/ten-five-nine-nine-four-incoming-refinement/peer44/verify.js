"use strict";
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


function independentRefinementPeer(i){
 const checks=[],check=(name,ok,data={})=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...data});},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 const g=i.files.generic.text,n=i.files.numeric.text,p=i.parent_generic,api=JSON.parse(i.files.api.text),inv=i.inverse;
 const expected={generic:"53629bf6c72724c50148567a94ea3bcc69752fb7",numeric:"93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",api:"5aaf04e0f5ce89437c53441a6e20019f2efd4804",types:"341ad0ca7110d451342387ea934a3bb88b417d18",genericAudit:"07794c33036fe32b8fe01e443e2fb6e20d321004",numericAudit:"12d61edd7f5c45b364638ebec2bf1ba7f8f02b90"};
 for(const[k,h]of Object.entries(expected))check("frozen file "+k,git(i.files[k].text)===h&&i.files[k].git_blob===h,{git_blob:h});
 check("exact two public parents and numeric template",git(p)==="37ea4aad1ae90e2a65699c4c32abfac387da3ad4"&&git(i.parent_fourth)==="3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463"&&git(i.numeric_baseline)==="e0f8a44d2559c5ec7a098029d51fbc0a0924bf3c");
 function def(s,name){let k=s.indexOf("def "+name+" ");if(k<0)throw Error(name);let e=s.indexOf("\n\n",k);return s.slice(k,e<0?s.length:e);}
 const oldTail=def(p,"SecondTail").split(":=\n")[1].split(" ∨\n"),newTail=def(g,"RefinedSecondTail").split(":=\n")[1].split(" ∨\n");
 check("exact clauses2/3/5/6 retained",oldTail.length===6&&newTail.length===4&&same(newTail,[1,2,4,5].map(x=>oldTail[x])));
 check("exact clauses1/4 removed",oldTail[0].includes("b 2 = 4 ∧ b 3 = 4")&&oldTail[3].includes("b 2 = 4 ∧ b 3 = 7"));
 const tuples=newTail.map(s=>[...s.matchAll(/(?:\(|∧)\s*[ab] [23] = (\d+)/g)].map(x=>+x[1]));
 check("four retained coefficient correlations",same(tuples,[[9,9,9,4],[9,9,9,9],[9,14,9,6],[14,14,6,17]]));
 check("all retained actual carry correlations",newTail.every(s=>count(s,"∧")===7&&s.includes("carry b 3")&&s.includes("carry b 4")&&s.includes("carry b (B-3)")&&s.includes("carry b (B-4)")));
 check("seven common second-profile fields identical",def(g,"RefinedSecondProfile").replace("RefinedSecondProfile","SecondProfile").replace("RefinedSecondTail","SecondTail")===def(p,"SecondProfile"));
 check("nearest-growing and complete outer cases unchanged",def(g,"FourIncomingRefinement").replace("FourIncomingRefinement","TwoIncomingCases").replace("RefinedSecondProfile","SecondProfile")===def(p,"TwoIncomingCases"));
 check("nearest nongrowing5/2/14/14 remains",newTail[3].includes("a 2 = 14 ∧ a 3 = 14"));
 check("old full13 cases used once",count(g,"have hold := two_incoming_ten_five_nine_nine_cases")===1&&g.includes("b a B A hb ha hBA hba hW h0 h1 h2 h3"));
 check("new full12 used once on v-c",count(g,"have hfourth := two_incoming_two_eleven_four_fourth_cases")===1&&g.includes("v c V C hv hc hVC hvc"));
 check("target width is B through exact hCB",g.includes("(by simpa only [hCB] using hB)"));
 check("actual b0/b1/b2 supplied through full hcb",["0","1","2"].every(j=>g.includes("((hcb "+j+" (by omega)).trans hb"+j+")")));
 check("actual b3 supplied through same hcb",g.includes("have hsame : nextColumns c C 3 = b 3 := hcb 3 (by omega)")&&g.includes("rw [hsame] at hfourth"));
 check("new theorem excludes precisely bad4/7 arms",i.parent_fourth.includes("nextColumns q Q 3 = 9 ∨ nextColumns q Q 3 = 15 ∨")&&i.parent_fourth.includes("nextColumns q Q 3 = 18 := by")&&g.includes("b 2 = 4 → b 3 ≠ 4 ∧ b 3 ≠ 7"));
 check("removed conjunction projections correct",["h1.2.2.1","h1.2.2.2.1","h4.2.2.1","h4.2.2.2.1"].every(x=>g.includes(x))&&g.includes("((hprune hb2).1 hb3)")&&g.includes("((hprune hb2).2 hb3)"));
 check("four unchanged proof terms use correct Or positions",["exact Or.inl h2","exact Or.inr (Or.inl h3)","exact Or.inr (Or.inr (Or.inl h5))","exact Or.inr (Or.inr (Or.inr h6))"].every(s=>g.includes(s)));
 check("nearest-growing proof passed directly",g.includes("· exact Or.inl hG"));
 check("all common second fields returned",g.includes("⟨hB, hb0, hb1, hl1, hl2, hr1, hr2, htailNew⟩"));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 check("exact two generic direct imports",same(imports(g),["P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth"]));
 check("numeric only new generic, no template import",same(imports(n),["P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement"]));
 check("no proof holes meta bridge or scalar reproof",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\belab\b|\brun_tac\b|\bnative_decide\b|private theorem actual_)/.test(g+n));
 const endpoints=[];
 function args(h){let s=h.slice(h.indexOf("\n")+1),out=[];while(s.trimStart()[0]==="("){s=s.trimStart();let d=0,e=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")"&&--d===0){e=j;break;}}if(e<0)throw Error("binder");const z=s.slice(1,e);out.push(...z.slice(0,z.indexOf(":")).trim().split(/\s+/));s=s.slice(e+1);}return{names:out,result:s.trim().replace(/^:\s*/,"")};}
 for(let k=0;k<api.public_endpoints.length;k++){const e=api.public_endpoints[k],s=k?n:g,audit=k?i.files.numericAudit.text:i.files.genericAudit.text,b=args(e.header);check("complete source type "+e.endpoint,count(s,e.header+" := by")===1&&same(b.names,e.explicit_arguments)&&b.result===e.result_type&&b.names.length===e.arity);check("complete imported example "+e.endpoint,count(audit,e.header.replace(/^theorem \w+/,"example")+" := by")===1&&audit.includes("exact "+e.endpoint+" "+e.explicit_arguments.join(" "))&&audit.includes("#print axioms "+e.qualified_endpoint));endpoints.push(e);}
 check("full23/10/10 interfaces",same(endpoints.map(e=>e.arity),[23,10,10])&&api.total_explicit_arguments===43);
 const oldC=def(i.numeric_baseline,"CanonicalFourIncoming"),newC=def(n,"CanonicalFourIncoming"),oldEnd=oldC.lastIndexOf("\n    FourIncoming"),newEnd=newC.lastIndexOf("\n    FourIncoming");
 check("eight same witnesses and all16 facts exact",oldEnd>0&&newEnd>0&&oldC.slice(0,oldEnd)===newC.slice(0,newEnd)&&newC.includes("∃ a A b B c C v V,")&&count(newC.slice(0,newEnd),"∧")===16);
 check("only final canonical predicate replaced",newC.slice(newEnd)==="\n    FourIncomingRefinement (columnSum b B) (columnSum a A) B A");
 const construction=s=>s.slice(s.indexOf("  obtain ⟨a, A, ha, haAdm"),s.indexOf("  have hreturn :="));
 check("whole four-step canonical construction byte-exact",construction(n)===construction(i.numeric_baseline)&&count(construction(n),"canonical_step_pair_predecessor ")===4);
 const ctor="exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,\n    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hreturn⟩";
 check("all25 constructor slots exact",n.includes(ctor)&&i.numeric_baseline.includes(ctor));
 check("full generic23 call order exact",n.includes("(columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)\n    V C B A hvAdm hcAdm hbAdm haAdm hVC hvc hCB hcb hBA hba"));
 check("actual age4 and SAME supplied d retained",endpoints[2].header.includes("(hk : 4 ≤ k)")&&endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)")&&endpoints[2].result_type==="CanonicalFourIncoming (orbit 196 (k-4)) d L");
 const age=s=>s.slice(s.indexOf("  have hage : k-4+4"),s.indexOf("  exact four_reverse_add_",s.indexOf("  have hage : k-4+4")));
 check("actual time proof byte-exact",age(n)===age(i.numeric_baseline)&&age(n).includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
 check("canonical helper byte-exact",git(inv.copied_helper.declaration)===inv.copied_helper.git_blob&&n.includes(inv.copied_helper.declaration)&&i.numeric_baseline.includes(inv.copied_helper.declaration));
 const dr=[];
 function delta(z,name){let s=z.before;if(git(s)!==z.before_git_blob||git(z.after)!==z.after_git_blob)throw Error("delta ends");for(const t of z.stages){if(git(s)!==t.before_git_blob)throw Error("before");for(const p of t.positions)if(s.slice(p,p+t.old.length)!==t.old)throw Error("position");s=t.positions.reduceRight((s,p)=>s.slice(0,p)+t.new+s.slice(p+t.old.length),s);if(git(s)!==t.after_git_blob)throw Error("after");}if(s!==z.after)throw Error("full forward");for(const t of [...z.stages].reverse()){const ps=t.positions.map((p,j)=>p+j*(t.new.length-t.old.length));for(const p of ps)if(s.slice(p,p+t.new.length)!==t.new)throw Error("inverse literal");s=ps.reduceRight((s,p)=>s.slice(0,p)+t.old+s.slice(p+t.new.length),s);if(git(s)!==t.before_git_blob)throw Error("inverse stage");}if(s!==z.before)throw Error("full inverse");dr.push({name,before:z.before_git_blob,after:z.after_git_blob,stages:z.stages.length,positions:z.stages.reduce((s,t)=>s+t.positions.length,0)});}
 for(const z of inv.full_file_creations){delta(z,"creation:"+z.name);if(z.after!==i.files[z.name].text)throw Error("selected creation");}
 delta(inv.whole_numeric_derivation,"whole numeric");
 for(const[k,z]of Object.entries(inv.component_derivations)){delta(z,k);const old=k==="canonical_four_incoming"?i.numeric_baseline:p,current=k==="canonical_four_incoming"?n:g;if(!old.includes(z.before)||!current.includes(z.after))throw Error("actual component");}
 check("all complete creation/numeric/component inverses",dr.length===11&&inv.whole_numeric_derivation.before===i.numeric_baseline&&inv.whole_numeric_derivation.after===n);
 check("exact22 stages and28 positions",dr.reduce((s,z)=>s+z.stages,0)===22&&dr.reduce((s,z)=>s+z.positions,0)===28);
 return{schema:"p196-thin-10599-independent-checks-v1",status:"PASS_SOURCE_API_MATH_NATIVE_PENDING",checks:checks.length,results:checks,details:{public_endpoints:endpoints,retained_tail_clauses:newTail.map((text,j)=>({old_ordinal:[2,3,5,6][j],text})),removed_tail_clauses:[0,3].map(j=>({old_ordinal:j+1,text:oldTail[j]})),coefficient_tuples:tuples,inverses:dr,canonical_witnesses:8,canonical_and_physical_facts:16,new_scalar_queries:0},execution:{lean:0,native:0,provider:0,payload:0,refs:0}};
}
