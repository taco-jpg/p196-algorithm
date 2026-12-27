export function verifyFifthIndependent(e,pin) {
 const checks=[], check=(name,ok,detail={})=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const source=e.source,api=e.api,dep=e.dependencies;
 check("exact current source",pin(source).git_blob==="278e6096e853373c1afbc07cc7cd40e5b6e25e38");
 check("source API matches complete source",eq(pin(source),api.source));
 check("no proof holes or new axioms",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
 check("one accepted Carry import",eq([...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]));
 check("no new private-name projection machinery",!/^macro /m.test(source));
 check("eight complete own declarations",api.own_declarations.length===8);
 for(const d of api.own_declarations){check("own complete span "+d.name,source.slice(d.start_utf16,d.end_utf16)===d.text);check("own declaration digest "+d.name,eq(pin(d.text),d.pin));check("own exact header "+d.name,d.text.startsWith(d.header));}
 check("exact two public endpoints",api.public_types.length===2);
 for(const p of api.public_types){const d=api.own_declarations.find(d=>p.name.endsWith("."+d.name));check("public complete exact type "+p.name,!!d&&!d.private&&p.header===d.header&&eq(pin(p.header),p.pin));}
 const prints=[...source.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 check("same namespace two imported-axiom targets",eq(prints,api.public_types.map(p=>p.name.split(".").at(-1))));
 check("public witnesses remain same positive return",api.public_types.every(p=>p.header.includes("(k : Nat) (R : Nat → List Nat) (hk : 0<k)")&&p.header.includes("ReturningRightCaps (304*k) R")&&p.header.includes("(hw : 5≤(R 0).length)")&&p.header.includes("capCell k R 9 4=6")&&p.header.includes("capCell k R 9 3=10")&&p.header.includes("capCell k R 9 2=10")&&p.header.includes("capCell k R 9 1=6")));
 check("full source-only status retained",source.includes("This new source has not been compiled."));
 check("complete supplied sources",api.complete_supplier_source_files.length===13);
 const byModule=new Map();
 for(const s of api.complete_supplier_source_files){const text=e.suppliers[s.role];check("complete source "+s.module,typeof text==="string"&&eq(pin(text),s.pin));check("accepted same object source digest "+s.module,e.map[s.module]?.source_sha256===s.pin.sha256);const imports=[...text.matchAll(/^import (\S+)/gm)].map(m=>m[1]);check("source imports "+s.module,eq(imports,s.imports));byModule.set(s.module,text);}
 check("complete consumed supplier spans",api.complete_consumed_supplier_spans.length===53);
 for(const s of api.complete_consumed_supplier_spans){const text=byModule.get(s.module);check("supplier whole span "+s.module+"."+s.name,typeof text==="string"&&text.slice(s.start_utf16,s.end_utf16)===s.text);check("supplier digest "+s.name,eq(pin(s.text),s.pin));check("supplier header "+s.name,s.text.startsWith(s.header));}
 const rec=dep.complete_accepted_records,keys=Object.keys(rec);
 check("exact accepted closure size",keys.length===104&&dep.pending_provider_count===0&&!dep.input_map_union);
 for(const m of keys)check("full admitted record "+m,eq(rec[m],e.map[m]));
 const needed=new Set(),external=new Set();function visit(m){if(!m.startsWith("P196.")){external.add(m);return;}if(needed.has(m))return;check("import supplier exists "+m,!!rec[m]);needed.add(m);for(const i of rec[m].imports)visit(i);}visit("P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement");
 check("transitive import walk exactly104",eq([...needed].sort(),keys.sort()));
 const order=dep.topological_accepted_order,pos=new Map(order.map((m,i)=>[m,i]));
 check("topological order exact",order.length===104&&new Set(order).size===104);
 for(const m of order)for(const i of rec[m].imports)if(i.startsWith("P196."))check("topological dependency "+m+" <- "+i,pos.has(i)&&pos.get(i)<pos.get(m));
 check("no Sixth proof prerequisite",!keys.some(m=>m.includes("SixthProfile")));
 const span=n=>api.complete_consumed_supplier_spans.find(s=>s.name===n);
 check("actual terminal supplier has right suffix equality",span("even_edge_last_output").header.includes("(tableFrame (t%76)).targetRight.headD 0=")&&span("even_edge_last_output").header.includes("exitCarry (word t++R) (lowIn t)")&&span("even_edge_last_output").header.includes("(hlen : (word t++R).length=Z.length)"));
 check("exact phase8 literal frame",span("f8").text.trim()==="def f8 : Frame := ⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩");
 check("actual phase8 terminal instantiation",source.includes("have ht := even_edge_last_output 8 (periodicRow (304*k) R 8) (Q 9)")&&source.includes("change 5=4+exitCarry (Q 8) (lowIn 8)+((Q 8).reverse.headD 0+0)%10 at ht"));
 check("actual inlet uses physical neighboring cell",source.includes("let p := cell (Q 8) (j-1)")&&source.includes("let e := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)"));
 check("row endpoint scan uses drop/take length",source.includes("rw [←hlen 8,List.drop_length]")&&source.includes("rw [←hlen 8,List.take_length]"));
 check("index parameterization",source.includes("let j := 3+(R 0).length")&&source.includes("j+i=(word u).length+((R 0).length-(5-i))"));
 const floor=n=>Math.floor(n/10),nat=Array.from({length:19},(_,i)=>i),bits=[0,1];
 let terminal=0,last=0,ten=0,six=0,image=0,width5=0;
 for(const d of nat)for(const l of bits)if(1===floor(d+l)+d%10){check("scalar terminal "+d+","+l,d===1||d===10);terminal++;}
 for(const d of[1,10])for(const p of nat)for(const e0 of bits){const l=floor(p+e0),h=floor(d);if(6===(d+l)%10+(p+h)%10){check("scalar last predecessor "+[d,p,e0],p===5||p===14);last++;}}
 for(const x of[5,14])for(const p of nat)for(const e0 of bits)for(const r of bits){const l=floor(p+e0),h=floor(x+r),out=(x+l)%10+(p+h)%10;if(out===10){check("scalar ten predecessor "+[x,p,e0,r],p===5||p===14);ten++;}if(out===6){check("scalar six predecessor "+[x,p,e0,r],p===1||p===10);six++;}}
 const image_values=new Set();
 for(const z of[1,10])for(const p of nat)for(const e0 of bits)for(const r of bits){const l=floor(p+e0),h=floor(z+r),y=(z+l)%10+(p+h)%10;check("scalar fifth upper "+[z,p,e0,r],y<=11);image_values.add(y);image++;if(p===0){check("width5 exact zero-neighbor image "+[z,e0,r],y===1);width5++;}}
 const relations=(y,c)=>(c===0&&((y<=9&&y!==2&&y!==4&&y!==7)||y===15))||(c===1&&((y<=10&&y!==2&&y!==6&&y!==8)||y===14));
 const rel=span("returning_phase_nine_fifth_last_late_twenty_relation");
 check("accepted later relation excludes eleven",rel.header.includes("capCell k R 9 5≤9")&&rel.header.includes("capCell k R 9 5=15")&&rel.header.includes("capCell k R 9 5≤10")&&rel.header.includes("capCell k R 9 5=14"));
 for(let y=0;y<=18;y++)for(const c of bits)if(y<=11&&relations(y,c))check("accepted later relation conjunction "+[y,c],y<=10);
 const word8=[16,5,8,3,11,14,9,0],word9=[7,12,13,11,5,7,4,10];let carry=1;const scan=[carry];for(const x of word9){carry=floor(x+carry);scan.push(carry);}check("minimum width predecessor is actual bulk index7",word8[7]===0&&api.math_interface.width_five.phase8_left_neighbor===0);
 check("minimum width phase9 entering carry is1",carry===1&&eq(scan,[1,0,1,1,1,0,0,0,1])&&api.math_interface.width_five.phase9_first_forward_carry===1);
 check("width5 source retains actual boundary calculation",source.includes("dsimp [p,j,Q,fullRow,cell]")&&source.includes("unfold fifthLastLowAtNine")&&source.includes("rw [hwidth]"));
 check("final proof uses same hypotheses and accepted Carry theorem",source.includes("have preceding := returning_phase_nine_suffix_predecessor k R hk h hw ha hb hc hd")&&source.includes("have relation := returning_phase_nine_fifth_last_late_twenty_relation\n    k R hk h hw ha hb hc hd")&&source.includes("rcases relation with h0 | h1 <;> omega"));
 return {schema:"p196.e8.phase-nine-fifth-predecessor-bound.root-independent-checks.v1",status:"PASS_SOURCE_AND_EXACT_INTERFACE_ONLY_UNCOMPILED",source:pin(source),check_count:checks.length,checks,finite_scalar_cases:{terminal,last,ten,six,image,width5,image_values:[...image_values].sort((a,b)=>a-b)},accepted_suppliers:104,own_declarations:8,public_endpoints:2,compiled:false,new_accepted_endpoints:0};
}