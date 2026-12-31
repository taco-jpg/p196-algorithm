
function residualInverseToolkit(){
 const d=x=>x%10,c=x=>Math.floor(x/10),fm=new Map(),gm=new Map(),rm=new Map();
 function flat(a,b,rs){const key=JSON.stringify([a,b,rs]);if(fm.has(key))return fm.get(key);if(!rs.length)return[[]];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(q+bp)===b&&d(q+a)+d(q+bp)===r)
   for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
  fm.set(key,out);return out;
 }
 function grow(p,a,b,rs){const key=JSON.stringify([p,a,b,rs]);if(gm.has(key))return gm.get(key);if(!rs.length)return[0,1].some(z=>c(p+z)===b)?[[]]:[];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(p+bp)===b&&d(q+a)+d(p+bp)===r)
   for(const suffix of grow(q,ap,bp,tail))out.push([q,...suffix]);
  gm.set(key,out);return out;
 }
 function roots(p){const key=JSON.stringify(p);if(rm.has(key))return rm.get(key);if(!p.length)return[[]];const out=flat(0,0,p).map(q=>q.slice());
  for(let q=0;q<=18;q++)if(d(q)+1===p[0])for(const suffix of grow(q,c(q),1,p.slice(1)))out.push([q,...suffix]);
  const positive=out.filter(q=>q[0]>0);rm.set(key,positive);return positive;
 }
 function layer(ps,cap){const out=[],seen=new Set();for(let i=ps.length-1;i>=0;i--){const r=roots(ps[i]);for(let j=r.length-1;j>=0;j--){const k=JSON.stringify(r[j]);if(!seen.has(k)){seen.add(k);out.push(r[j]);if(out.length>cap)return{status:"STATE_CAP",cap,partial_count:out.length};}}}return{status:"COMPLETE",values:out.reverse()};}
 return {roots,flat,grow,layer};
}
function reviewGrowingSixth(I,pin){
 const checks=[],ok=(id,p,evidence=null)=>checks.push({id,passed:!!p,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),set=x=>x.map(y=>JSON.stringify(y)).sort();
 const S=I.source.text,A=I.full_audit.text,Q=I.imported_audit.text,C=I.consumer.text,CA=I.consumer_full.text,CQ=I.consumer_imported.text;
 for(const [name,row] of Object.entries(I.bound_bodies))ok("identity."+name,same(pin(row.text),row.pin));
 const header=(s,n)=>{const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error(n);return s.slice(m.index+m[0].length,s.indexOf(":= by",m.index)).trim();};
 const names=s=>[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 ok("public.core_two",same(names(S),I.core_names));ok("public.consumer_one",same(names(C),I.consumer_names));
 const examples=s=>[...s.matchAll(/^example\b/gm)].map(m=>s.slice(m.index+7,s.indexOf(":=",m.index)).trim());
 const ae=examples(A),ce=examples(CA);
 ok("audit.core_count",ae.length===2);ok("audit.consumer_count",ce.length===1);

 for(let i=0;i<2;i++){
 const h=header(S,I.core_names[i]);ok("fulltype.core."+i,norm(h)===norm(I.expected_core[i]));
 ok("audit.full_core."+i,norm(ae[i])===norm(h.replace(/\bgrowingSixthPrefixes\b/g,JSON.stringify(I.initial))));
 }
 ok("fulltype.consumer",norm(header(C,I.consumer_names[0]))===norm(I.expected_consumer));
 ok("audit.full_consumer",norm(ce[0])===norm(I.expected_consumer));
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ok("prints.core",same(prints(S),I.core_names));
 ok("prints.full",same(prints(A),I.core_names.map(x=>"DecimalTerminalGrowingSixthExclusion."+x)));
 ok("prints.imported",same(prints(Q),prints(A)));
 ok("prints.consumer",same(prints(C),I.consumer_names.map(x=>"Direct196Overflow.BFiveTwelveTenTwelveNineExcluded."+x)));
 ok("prints.consumer_audits",same(prints(CA),prints(C))&&same(prints(CQ),prints(C)));
 ok("no_admissions",![S,C].some(s=>/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s.replace(/\/--?[\s\S]*?-\//g,""))));
 const imports=s=>[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
 ok("imports.core",same(imports(S),["P196.DigitCarry.TerminalNineGrowingCylinders"]));
 ok("imports.consumer",same(imports(C),["P196.Direct196Overflow.BFiveTwelveTenTwelveNineSelected","P196.DigitCarry.TerminalGrowingSixthExclusion"]));

 const F=I.bound_bodies.foundation.text,T=I.bound_bodies.terminal_core.text,sel=I.bound_bodies.selected_s.text;
 ok("selected.same_own_row",sel.includes("Canonical (orbit 196 (t-1)) z R"));
 ok("selected.far5",sel.includes("carry (columnSum z R) (R-5)=k"));
 ok("selected.k1",sel.includes("a=1 ∧ b=1 ∧ c=1 ∧ r=1 ∧ k=1"));
 ok("selected.room",sel.includes("9≤R"));
 ok("selected.five_head",sel.includes("wordPrefix (columnSum z R) 5=[14,16,12,18,9]"));
 ok("api.carry_recurrence",F.includes("| i + 1 => (q i + carry q i) / 10"));
 ok("api.column_symmetric",F.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
 ok("api.column_upper",F.includes("∀ i, i < L → columnSum d L i ≤ 18"));
 ok("api.carry_bit_bound",F.includes("∀ i, i ≤ L → carry q i ≤ 1"));
 ok("api.numeric_width",F.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 ok("api.terminal_actual",T.includes("theorem terminalBit_actual")&&T.includes("(hd : ∀ j,j<K → d j≤9) (hi : 1≤i) (hend : i≤K)"));
 ok("api.prefix_inverse_general",T.includes("(hn : 1≤n) (hk : n≤K)")&&T.includes("cols (columnSum d K) 0 n ∈ rootsInvClosed"));
 const cells=[];for(let q=0;q<=18;q++)for(let z=0;z<2;z++)if(Math.floor((q+z)/10)===1)cells.push({q,z});
 ok("far5.lower",cells.every(x=>x.q>=9),cells);ok("far5.upper",cells.every(x=>x.q<=18));
 ok("far5.all_ten",same([...new Set(cells.map(x=>x.q))],Array.from({length:10},(_,i)=>9+i)));
 ok("far5.wrapped_nine",cells.some(x=>x.q===9&&x.z===1));
 ok("width.six_age10",10+11>4*5,"s>=10,K<=5 contradict s+11<=4K");

 const initial=Array.from({length:10},(_,i)=>[14,16,12,18,9,9+i]);
 ok("initial.record",same(I.root_record.initial,initial));
 const im=/^def growingSixthPrefixes : List \(List Nat\) := (\[[^\n]*\])$/m.exec(S);
 ok("initial.source",!!im&&same(JSON.parse(im[1]),initial));
 const kit=residualInverseToolkit();let ps=initial;const layers=[ps],counts=[ps.length],order=[];
 for(let n=0;n<=11;n++){
 if(n){const r=kit.layer(ps,4000);if(r.status!=="COMPLETE")throw Error("Unexpected cap"+n);ps=r.values;layers.push(ps);counts.push(ps.length);
 const m=new RegExp("^def sixthLayer"+n+" : List \\(List Nat\\) := (\\[[^\\n]*\\])$","m").exec(S);
 ok("layer."+n+".literal",!!m&&same(ps,JSON.parse(m[1])));
 ok("layer."+n+".certificate",norm(header(S,"sixthLayer"+n+"_checked"))===norm(": inverseLayerClosed "+(n===1?"growingSixthPrefixes":"sixthLayer"+(n-1))+"=sixthLayer"+n));
 }
 ok("layer."+n+".record_order",same(ps,I.lean_record.layers[n]));
 ok("layer."+n+".root_set",same(set(ps),set(I.root_record.layers[n])));
 ok("layer."+n+".range",ps.every(p=>p.length===6&&0<p[0]&&p.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
 ok("layer."+n+".dedup",new Set(set(ps)).size===ps.length);
 order.push({depth:n,ordered_equal: same(ps,I.root_record.layers[n])});
 }
 ok("complete.counts",same(counts,[10,6,29,30,18,20,17,2,5,4,2,0]));
 ok("complete.empty",layers[11].length===0);ok("complete.exact_depth",layers.slice(0,11).every(x=>x.length>0));
 ok("complete.last_two",same(layers[10],[[1,6,2,14,1,12],[1,6,2,14,1,13]]));
 ok("order.original_sorted_only",same(order.filter(x=>!x.ordered_equal).map(x=>x.depth),[2,3,4,5,6]));
 ok("mode.exceptional_outer_ten",[[10,9,3,4,18,9],[10,9,3,13,18,9]].some(q=>kit.roots(q).some(p=>p[0]===9)));
 ok("certificate.eleven_names",Array.from({length:11},(_,i)=>"sixthLayer"+(i+1)+"_checked").every(n=>S.slice(S.indexOf("private theorem eleven_layer_certificate")).includes(n)));

 const old=I.original_source.text,parent=I.bound_bodies.t9_source.text;
 ok("finding.original_private_sound",parent.includes("private theorem inverseLayerClosed_sound")&&old.includes("have hmem := inverseLayerClosed_sound"));
 ok("finding.original_private_first",parent.includes("private theorem inverseLayersClosed_first")&&old.includes("rw [inverseLayersClosed_first]"));
 ok("repair.block_present",S.includes(I.repair_insert));
 const inverse=S.replace(I.repair_insert,"").replace(/\bsix_inverseLayerClosed_sound\b/g,"inverseLayerClosed_sound").replace(/\bsix_inverseLayersClosed_first\b/g,"inverseLayersClosed_first");
 ok("repair.complete_inverse",inverse===old);
 ok("repair.exact_forward",old.replace("theorem actual196_six_prefix_ancestry_closed",I.repair_insert+"theorem actual196_six_prefix_ancestry_closed").replace("have hmem := inverseLayerClosed_sound","have hmem := six_inverseLayerClosed_sound").replace("rw [inverseLayersClosed_first]","rw [six_inverseLayersClosed_first]")===S);
 const decl=(s,n)=>{const start=s.indexOf("private theorem "+n+" ");if(start<0)throw Error(n);const end=s.indexOf("\n\n",start);return s.slice(start,end);};
 for(const n of ["inverseLayerClosed_sound","inverseLayersClosed_first"]){
 ok("repair.literal_attributed_bridge."+n,decl(S,"six_"+n).replace("six_"+n,n)===decl(parent,n));
 }
 ok("repair.attribution",I.repair_insert.includes("explicit")&&I.repair_insert.includes("source092900c3"));
 ok("repair.no_unavailable_calls",!S.includes("have hmem := inverseLayerClosed_sound")&&!S.includes("rw [inverseLayersClosed_first]"));
 for(const n of I.core_names)ok("repair.public_type."+n,header(S,n)===header(old,n));
 ok("api.public_mem_dedup",I.bound_bodies.accepted_prefix.text.includes("theorem mem_dedup"));
 ok("clock.generic_guard",S.includes("(ht : k+10≤t)")&&S.includes("have hK : 6≤K"));
 ok("clock.own_age",S.includes("Canonical (orbit 196 (t-k)) d K"));
 ok("clock.same_step",S.includes("actual_prefix_inverse_closed (orbit 196 s) d e K J 6 hd hstep"));
 ok("clock.minus_join",S.includes("have htime : s-k=t-(k+1) := by dsimp [s]; omega"));
 ok("clock.bound21",11+10===21&&S.includes("actual196_six_prefix_ancestry_closed t 11 J e"));

 const tuples=(s,prefix)=>{const start=s.indexOf(prefix);if(start<0)throw Error(prefix);return s.slice(start+prefix.length,s.indexOf("⟩",start)).replace(/\s+/g,"");};
 ok("consumer.entire_same_tuple",tuples(C,"rcases history with ⟨")===tuples(sel,"exact ⟨sameCan,").replace(/^/,"sameCan,"));
 ok("consumer.same_far5",C.includes("have hfar : carry (columnSum z R) (R-5)=1 := far5.trans kOne"));
 ok("consumer.terminal_actual_six",C.includes("terminalBit_actual d K 6 hc.2.1 (by decide) hK"));
 ok("consumer.reverse_index",C.includes("have hidx : K+1-6=K-5 := by omega"));
 ok("consumer.binary_witness",C.includes("List.any_eq_true.mp ht")&&C.includes("List.mem_range.mp hz"));
 ok("consumer.upper_same_ad",C.includes("ad.2.2.1 5 (by omega)"));
 ok("consumer.exact_six_from_five",C.includes("congrArg (fun xs : List Nat => xs ++ [columnSum z R 5]) selectedHead"));
 ok("api.wordprefix_reduces",I.bound_bodies.word_prefix.text.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 ok("api.cols_reduces",I.bound_bodies.accepted_prefix.text.includes("| n+1 => q i :: cols q (i+1) n"));
 ok("consumer.own_G_clock",C.includes("actual196_no_growing_sixth_late (t-1) R z (by omega) canZ hm"));
 ok("consumer.clock24",24-1>=21);
 ok("dependency.no_32_certificate",[S,C].every(s=>!s.includes("TerminalRemainingTenNineThree")&&!s.includes("remainingLayer")));
 ok("dependency.no_filtered_branch",[S,C].every(s=>!s.includes("TerminalSurvivingGrowthReturn")&&!s.includes("five_layer_return_checked")));
 ok("status.no_native",I.native_actions===0&&I.accepted_certificate_executions===0&&I.object_acquisitions===0);
 return {schema:"p196.terminal-growing-sixth.whole-peer-checks.v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_API_NATIVE_PENDING":"SOURCE_PEER_FINDINGS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,counts,independent_exact_layers:layers,original_sorted_order_comparison:order,original_finding:"Two imported T9 helpers are private; selected002416e3 repairs them using attributed local list bridges and exported mem_dedup.",native_actions:0,accepted_certificate_executions:0,object_acquisitions:0,qualification:"Distinct whole-source/API/math review with new finite calculations only. No Lean certificate or accepted provider execution. This does not close a native object inventory."};
}
