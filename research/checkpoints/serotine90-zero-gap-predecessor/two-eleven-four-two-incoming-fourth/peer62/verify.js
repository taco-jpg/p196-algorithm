"use strict";
// Exact-source and fixed-query reviewer; no Python, Lean, network, filesystem or provider actions.
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


function verify2114Independent(input,foundation) {
 const checks=[],details={};
 const check=(name,ok,data={})=>{if(!ok)throw Error(name+": "+JSON.stringify(data));checks.push({name,status:"PASS",...data});};
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),count=(s,t)=>s.split(t).length-1;
 const files=input.files,g=files.generic.text,n=files.numeric.text,api=JSON.parse(files.api.text);
 const pins={generic:"3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",numeric:"51674ac49fd926b3cdd62649a6c601e46b3fb310",api:"0be625ca699d340164bc0a1a0b8dfacc7d266f87",types:"d8cb9282a9e56237f05c989cc64237f95a0e785a",genericAudit:"fae9fb6a3a5b473fd57a91f1629a8c663bc0ca01",numericAudit:"6f0a54707cbbce973636cb6e054fb90200613796"};
 for(const[k,p]of Object.entries(pins))check("exact frozen "+k,files[k].git_blob===p&&git(files[k].text)===p,{git_blob:p,utf8_bytes:bytes(files[k].text).length});
 check("exact accepted Foundation source",git(foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("generic imports only Foundation",same([...g.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 check("numeric imports only the new generic",same([...n.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.ordered_sources[0].module]));
 check("no holes custom axioms or meta adapters",![g,n].some(s=>/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|elab|run_tac)\b/.test(s)));
 check("three exact public theorem declarations",g.match(/^theorem /gm)?.length===1&&n.match(/^theorem /gm)?.length===2);
 check("public profile retains actual nine coefficient and cut facts",g.includes(api.support_definitions.TwoElevenFourNongrowthProfile)&&count(api.support_definitions.TwoElevenFourNongrowthProfile,"∧")===8);
 function args(h){let s=h.slice(h.indexOf("\n")+1),out=[];for(;;){s=s.trimStart();if(s[0]!=="(")break;let d=0,e=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){e=i;break;}}if(e<0)throw Error("binder");const b=s.slice(1,e),c=b.indexOf(":");if(c<0)throw Error("type");out.push(...b.slice(0,c).trim().split(/\s+/));s=s.slice(e+1);}return{names:out,result:s.trim().replace(/^:\s*/,"")};}
 const publicRows=[];
 for(let i=0;i<api.public_endpoints.length;i++){
  const e=api.public_endpoints[i],src=i? n:g,audit=i?files.numericAudit.text:files.genericAudit.text;
  const b=args(e.header),example=e.header.replace(/^theorem \w+/,"example");
  check("full source boundary "+e.endpoint,count(src,e.header+" := by")===1&&src.includes("#print axioms "+e.endpoint));
  check("full explicit binder/result "+e.endpoint,same(b.names,e.explicit_arguments)&&b.names.length===e.arity&&b.result===e.result_type);
  check("full imported example "+e.endpoint,count(audit,example+" := by")===1&&audit.includes("exact "+e.endpoint+" "+b.names.join(" "))&&count(audit,"#print axioms "+e.qualified_endpoint)===1);
  check("exact five necessary alternatives "+e.endpoint,same([...e.result_type.matchAll(/= (\d+)/g)].map(x=>+x[1]),[9,15,16,17,18]));
  publicRows.push({endpoint:e.qualified_endpoint,arity:b.names.length,arguments:b.names,complete_type:e.header,result_type:e.result_type});
 }
 check("exact12/9/9 full30 interface",same(publicRows.map(x=>x.arity),[12,9,9])&&api.total_explicit_arguments===30);
 check("caller supplies full predecessor width and finite join",api.public_endpoints[0].header.includes("(hVQ : nextWidth v V = Q)")&&api.public_endpoints[0].header.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
 check("only target-width4 with no input clock or fourth assumption",api.public_endpoints[0].header.includes("(hW : 4 ≤ nextWidth q Q)")&&!api.public_endpoints[0].explicit_arguments.some(x=>["hG","hNG","h3","hV","hQ"].includes(x)));
 check("actual age2 and SAME supplied canonical d",api.public_endpoints[2].header.includes("(hk : 2 ≤ k)")&&api.public_endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)"));
 const copied=input.copied.copied_exact_declarations.map(r=>{const old=r.source_blob===input.copied.baseline_generic?input.baselines.generic:input.baselines.numeric,current=r.source_blob===input.copied.baseline_generic?g:n;check("exact copied helper "+r.name,count(old,r.source_declaration)===1&&count(current,r.source_declaration)===1&&git(r.source_declaration)===r.declaration_git_blob);return{name:r.name,source_blob:r.source_blob,declaration_git_blob:r.declaration_git_blob};});
 function delta(z,name){let s=z.before;check("delta endpoints "+name,git(s)===z.before_git_blob&&git(z.after)===z.after_git_blob);for(const st of z.stages){if(git(s)!==st.before_git_blob||st.positions.length!==st.occurrences)throw Error("stage identity");for(const p of st.positions)if(s.slice(p,p+st.old.length)!==st.old)throw Error("old position");s=st.positions.reduceRight((x,p)=>x.slice(0,p)+st.new+x.slice(p+st.old.length),s);if(git(s)!==st.after_git_blob)throw Error("stage result");}if(s!==z.after)throw Error("whole forward");for(const st of [...z.stages].reverse()){const ps=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));for(const p of ps)if(s.slice(p,p+st.new.length)!==st.new)throw Error("new position");s=ps.reduceRight((x,p)=>x.slice(0,p)+st.old+x.slice(p+st.new.length),s);if(git(s)!==st.before_git_blob)throw Error("reverse result");}if(s!==z.before)throw Error("whole reverse");return{name,stages:z.stages.length,positions:z.stages.reduce((z,s)=>z+s.positions.length,0),before:z.before_git_blob,after:z.after_git_blob};}
 const inv=input.inverse,ds=[];
 for(const f of inv.full_file_creations){ds.push(delta(f,"creation:"+f.name));if(f.after!==files[f.name].text)throw Error("creation source binding");}
 ds.push(delta(inv.whole_numeric_derivation,"whole numeric"));
 for(const[k,z]of Object.entries(inv.component_derivations)){ds.push(delta(z,k));if(!input.baselines.generic.includes(z.before)||!g.includes(z.after))throw Error("component binding");}
 check("all34 stages and39 exact positions",ds.reduce((s,x)=>s+x.stages,0)===34&&ds.reduce((s,x)=>s+x.positions,0)===39);
 check("numeric whole source follows exact original helper baseline",inv.whole_numeric_derivation.before===input.baselines.numeric&&inv.whole_numeric_derivation.after===n&&git(input.baselines.numeric)==="a721abf6a487bf1b5b31e2ccbb5b186e5252f22d");
 check("exact actual reflected carry transition API",foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")&&g.includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm"));
 check("actual growth delay uses previous coefficient",foundation.includes("extended q L (L - (i + 1)) =")&&g.includes("(q i + carry q (L-(i+1))) % 10")&&g.includes("rw [hd] at he"));
 check("short width3 uses actual inner output symmetry",g.includes("have hindex : L+1-1-1 = 2 := by omega")&&g.includes("columnSum_symmetric (extended q L) (L+1) 1 (by omega)")&&g.includes("rw [hv1, hv2] at hm"));
 check("earlier source width4 is proved internally",g.includes("have hVQeq : V+1 = Q")&&g.includes("have hV3 : V = 3 := by omega")&&g.includes("growing_one_five_twelve_fourth_lower v V hv hV hvG hv0 hv1 hv2"));
 check("exact q3 delayed lower bound transported by SAME full join",g.includes("have hv3 : nextColumns v V 3 = q 3 := hvq 3 (by omega)")&&g.includes("simpa only [hv3] using h"));
 check("last actual nongrowth cell consumes real low and reflected cuts",g.includes("rw [qh3] at ht3")&&g.includes("rw [ql3] at he3")&&g.includes("terminal_fourth_cases (q 3) (carry q (Q-4))"));
 check("no fixed fourth premise retained in the lower-bound helper",inv.component_derivations.growing_fourth_lower.after.includes("7 ≤ nextColumns q L 3")&&!inv.component_derivations.growing_fourth_lower.after.includes("(h3 :"));
 check("canonical widths use accepted exact decimalLength equality",n.includes("(DecimalQuantitativeMass.decimalLength_of_canonical")&&n.includes("rw [hW] at he hrep")&&n.includes("(step n) (step n) d e L hd he).mp rfl"));
 check("both numeric ancestors are internally constructed",n.includes("canonical_step_pair_predecessor (orbit n 1) d L")&&n.includes("canonical_step_pair_predecessor n a A hn ha")&&n.includes("(DecimalDigits.orbit_positive n hn 1) hd"));
 check("both finite joins have correct SAME orientation",n.includes("fun i hi => (hab i hi).symm")&&n.includes("((hda 0 (by omega)).symm.trans h0)")&&n.includes("simpa only [← hfourth] using hcases"));
 check("actual time shift uses exact orbit_add",foundation.includes("orbit n (a + b) = orbit (orbit n a) b")&&n.includes("have hage : k-2+2 = k := by omega")&&n.includes("(LychrelCertificates.orbit_add 196 (k-2) 2).symm"));
 // Recheck only the author's same nine finite column queries, using BigInt arithmetic.
 const queries=[],D=x=>x/10n,M=x=>x%10n,N=x=>Number(x);
 function ng(name,lo,hi,target,positive){let checked=0;const rows=[];for(let x=positive?1n:0n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(D(x+y)===BigInt(hi)&&M(x+BigInt(lo))+M(x+y)===BigInt(target))rows.push({x:N(x),low:lo,high:hi,right:N(y),low_next:N(D(x+BigInt(lo))),output:target});}queries.push({name,checked,rows});return rows;}
 ng("nearest_ng_output2",0,0,2,true);ng("nearest_ng_output11",0,0,11,false);ng("nearest_ng_output4",0,1,4,false);ng("positive_ng_outer1_impossible",0,0,1,true);
 let checked=0;const outer=[];for(let x=1n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(D(x+y)===1n&&M(x)+1n===1n)outer.push({x:N(x),low_next:N(D(x)),high_next:N(y)});}queries.push({name:"earlier_growth_outer1",checked,rows:outer});
 checked=0;const second=[];for(const a of outer)for(let x=0n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(D(x+y)===BigInt(a.high_next)&&M(x+BigInt(a.low_next))+M(BigInt(a.x+a.high_next))===5n)second.push({previous:a.x,x:N(x),low:a.low_next,high:a.high_next,right:N(y),low_next:N(D(x+BigInt(a.low_next))),output:5});}queries.push({name:"earlier_growth_second5",checked,rows:second});
 checked=0;const third=[];for(const a of second)for(let x=0n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(D(x+y)===BigInt(a.right)&&M(x+BigInt(a.low_next))+M(BigInt(a.x+a.right))===12n)third.push({previous:a.x,x:N(x),low:a.low_next,high:a.right,right:N(y),low_next:N(D(x+BigInt(a.low_next))),output:12});}queries.push({name:"earlier_growth_third12",checked,rows:third});
 checked=0;const fourth=[];for(const a of third)for(let x=0n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(D(x+y)===BigInt(a.right))fourth.push({previous:a.x,x:N(x),low:a.low_next,high:a.right,right:N(y),low_next:N(D(x+BigInt(a.low_next))),delayed:N(M(BigInt(a.x+a.right))),output:N(M(x+BigInt(a.low_next))+M(BigInt(a.x+a.right)))});}queries.push({name:"earlier_growth_fourth_delayed_lower",checked,rows:fourth});
 checked=0;const last=[];for(let x=0n;x<=18n;x++)for(let y=0n;y<=1n;y++){checked++;if(x>=7n&&D(x+y)===0n)last.push({x:N(x),low:1,high:0,right:N(y),output:N(M(x+1n)+M(x+y))});}queries.push({name:"target_fourth_exact_scalar_alternatives",checked,rows:last});
 check("same9 fixed queries reproduced independently with BigInt",same(queries,input.scalar_evidence.queries),{positions:queries.reduce((s,x)=>s+x.checked,0),row_counts:queries.map(x=>x.rows.length)});
 check("no positive nongrowth incoming into outer1",queries[3].rows.length===0);
 check("actual nearest1/5/12 and cut profile",same(queries.slice(0,3).map(q=>[q.rows[0].x,q.rows[0].low_next,q.rows[0].right]),[[1,0,0],[5,0,1],[12,1,0]]));
 check("earlier growth third coefficient8 or17",same([...new Set(third.map(x=>x.x))].sort((a,b)=>a-b),[8,17]));
 check("every actual delayed fourth is at least7",Math.min(...fourth.map(x=>x.output))===7);
 check("last five outputs with correct correlated high bit",same(last.map(x=>[x.x,x.right,x.output]),[[7,0,15],[7,1,16],[8,0,17],[8,1,18],[9,0,9]]));
 details.public_types=publicRows;details.copied_helpers=copied;details.inverse_pairs=ds;details.fixed_query_rows=queries;details.width_boundary={target_minimum:4,nearest_NG_width_at_least:4,earlier_growing_width_at_least_before_symmetry:3,short_width:3,successor_width:4,inner_indices:[1,2],contradictory_actual_coefficients:[5,12],derived_earlier_width_minimum:4};details.no_attainability_or_occurrence_claim=true;
 return {schema:"p196-two-eleven-four-independent-review-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks:checks.length,results:checks,details,native_or_elaboration_executed:false,provider_payload_ref_actions:0};
}
