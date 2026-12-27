"use strict";
function verifyOldestSbFourEdges(x) {
 const U=Function(x.utility.body+";return P196RawDataBytes;")(),checks=[];
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),ident=o=>({bytes:o.bytes,computed_git_blob:o.computed_git_blob,sha256:o.sha256});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(s,r)=>eq(id(s),r),norm=s=>s.replace(/\s+/g," ").trim(),count=(s,t)=>s.split(t).length-1;
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error("FAIL: "+name);};
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 function args(h){let i=h.indexOf("\n"),out=[];for(;;){while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")return out;const a=++i;let d=1;for(;i<h.length;i++){if(h[i]==="(")d++;else if(h[i]===")")d--;if(!d)break;}out.push(...h.slice(a,i).split(":")[0].trim().split(/\s+/));i++;}}
 function code(s){let out="",d=0,l=false,q=false,e=false;for(let i=0;i<s.length;i++){const a=s[i],b=s[i+1];if(l){if(a==="\n"){l=false;out+="\n";}continue;}if(d){if(a==="/"&&b==="-"){d++;i++;}else if(a==="-"&&b==="/"){d--;i++;}else if(a==="\n")out+="\n";continue;}if(q){if(e)e=false;else if(a==="\\")e=true;else if(a==='"')q=false;continue;}if(a==='"')q=true;else if(a==="-"&&b==="-"){l=true;i++;}else if(a==="/"&&b==="-"){d=1;i++;}else out+=a;}if(d||q)throw Error("source lexical boundary");return out;}
 function patch(s,t,rev=false){const a=rev?t.new:t.old,b=rev?t.old:t.new;if(s.slice(t.position,t.position+a.length)!==a)throw Error("span");return s.slice(0,t.position)+b+s.slice(t.position+a.length);}
 ck("complete input",x.schema==="p196-oldest-sb-four-edge-author-input-v1");
 ck("exact byte utility",same(x.utility.body,x.utility.identity)&&x.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const f=new Map(x.files.map(o=>[o.kind,o])),mods=new Map(x.sources.map(o=>[o.module,o])),pins=new Map([...x.sources,...x.donors].map(o=>[o.computed_git_blob,o]));
 ck("eight complete files",f.size===8&&x.files.length===8&&new Set(x.files.map(o=>o.path)).size===8);
 for(const o of x.files)ck("whole file "+o.kind,same(o.body,ident(o)));
 ck("four complete selected sources",x.sources.length===4&&mods.size===4);
 for(const o of x.sources){ck("whole source "+o.module,same(o.body,ident(o)));ck("source imports "+o.module,eq(imports(o.body),o.imports));}
 for(const o of x.donors)ck("complete helper donor "+o.module,same(o.body,ident(o)));
 const api=JSON.parse(f.get("api").body),ty=JSON.parse(f.get("types").body),cl=JSON.parse(f.get("closure").body),iv=JSON.parse(x.inverse.body),s=f.get("source").body,audit=f.get("audit").body,h=ty.full_header;
 const names=["w","v","u","q","t","W","V","U","Q","T","c","d","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","hc","hd","h0","h1","h2","h3","h4"];
 ck("selected full source",f.get("source").computed_git_blob==="33a66f183d07ce8a219b345ea4e3015cdb785efc");
 ck("selected complete audit",f.get("audit").computed_git_blob==="1c7db0451fd060fa8ec62f8bc21d113a1d06b0cc");
 ck("scope full32",eq(api.scope,{new_modules:1,full_endpoints:1,explicit_arguments:32})&&eq(args(h),names)&&eq(api.target.arguments,names));
 ck("entire source header",count(s,h+" := by")===1&&api.target.full_header===h);
 ck("entire imported header",ty.full_imported_header===h.replace(/^theorem\s+\S+/,"example")&&count(audit,ty.full_imported_header+" := by")===1);
 ck("complete audit call",norm(audit).includes(norm("exact @"+api.target.endpoint+" "+names.join(" "))));
 ck("both axiom-print sites",s.includes("#print axioms four_incoming_ten_four_fifteen_bits_zero")&&audit.includes("#print axioms "+api.target.endpoint));
 ck("one public/six private declarations",(code(s).match(/^theorem /gm)||[]).length===1&&(code(s).match(/^private theorem /gm)||[]).length===6);
 ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(code(s)));
 ck("only existing public clock imports",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]));
 ck("no caller growth or orbit premise",!/\bcarry\b|\borbit\b|\bCanonical\b/.test(h));
 for(const t of ["(hT : 6 ≤ T) (hc : c ≤ 1) (hd : d ≤ 1)","(h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 15)","(h3 : t 3 = 6+9*c) (h4 : t 4 = 4+9*d)","nextWidth w W = V","nextWidth v V = U","nextWidth u U = Q","nextWidth q Q = T","∀ i, i < V → nextColumns w W i = v i","∀ i, i < U → nextColumns v V i = u i","∀ i, i < Q → nextColumns u U i = q i","∀ i, i < T → nextColumns q Q i = t i"])ck("literal physical caller "+t,h.includes(t));
 ck("four admissible source rows",["(hw : Admissible W w)","(hv : Admissible V v)","(hu : Admissible U u)","(hq : Admissible Q q)"].every(t=>h.includes(t)));
 ck("exact bit conclusion",h.endsWith("c = 0 ∧ d = 0"));

 for(const t of [
 "have hqNG := ten_four_fifteen_nongrowth q Q hq (by omega) qOut0 qOut1 qOut2",
 "(growing_five_two_impossible u U hu (by omega) hG uOut0 uOut1)",
 "have hClock := two_incoming_two_eleven_clock w v W V hw hv hWV hwv",
 "have hWRoom : 5 ≤ W := by omega",
 "q 0 = 5","q 1 = 2","q 2 = 7","q 3 = 13+4*c","q 4 = 1+10*c+5*d",
 "u 0 = 2","u 1 = 11","u 2 = 3","u 3 = 6+2*c","u 4 = 10+5*c+3*d",
 "v 2 = 11","v 3 = 12+c",
 "have hvLo5 : carry v 5 = 1 := by omega",
 "have hCorrelatedFifth : 2*v 4 + carry v (V-5) = 29+5*c+3*d := by omega",
 "have hFifthBound : v 4 ≤ 15+c := by",
 "have hPair2 : w 2 = 7+9*carry w (W-2) ∧ carry w 3 = carry w (W-2)",
 "have hPair3 : w 3 = 5+c+9*carry w (W-3)",
 "have hDelayed : (w 3 + carry w (W-4)) % 10 ≤ 6+c",
 "Nat.mod_lt (w 4 + carry w 4) (by decide : 0 < 10)",
 "have hEmit4 := growing_successor_emission w W 3 hw (by omega) hG",
 "simp only [Nat.reduceAdd] at hEmit4",
 "have hcZero : c = 0 := by omega\n  exact ⟨hcZero, by omega⟩"
 ])ck("physical proof fact "+t,s.includes(t));
 ck("complete M3 port extraction",norm(s).includes(norm("obtain ⟨hWFour, hVFive, hWVPlus, hwG, hvNG, hv0, hv1, hvLo1, hvLo2, hvHi1, hvHi2, hw0, hwLo1, hwPorts⟩ := hClock")));
 ck("derived equal nongrowing widths",["Q = T","U = Q","V = U"].every(t=>s.includes(t+" := by")));
 const cells=[["q",0],["q",1],["q",2],["q",3],["q",4],["u",0],["u",1],["u",2],["u",3],["u",4],["v",2],["v",3],["v",4]];
 ck("thirteen complete nongrowing cells",(s.match(/^    folded_step /gm)||[]).length===13);
 for(const [r,j] of cells){const p=r+j;ck("successor-index normalization "+p,s.includes("simp only [Nat.reduceAdd] at "+p+"LoB "+p+"HiB "+p+"Low "+p+"High "+p+"Emit"));}
 ck("two actual oldest port alternatives",s.includes("rcases hwPorts with ⟨hW1, hLow2, _hHigh1⟩ | ⟨hW1, hLow2, _hHigh1⟩")&&s.includes("growing_fifth_bound_from_actual_ports w W 0 c")&&s.includes("growing_fifth_bound_from_actual_ports w W 1 c"));
 ck("both bounds use the SAME full edge",count(s,"hw hWRoom hwG (by decide) hc hW1 hLow2 wOut2 wOut3")===2&&count(s,"rw [hOut4] at hBound")===2);
 ck("exact supplier public headers",api.suppliers.every(o=>pins.get(o.source.computed_git_blob).body.includes(o.public_header+" := by")));
 ck("exact accepted-source interface selection",api.suppliers[0].source.computed_git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3"&&api.suppliers[1].source.computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
 ck("whole inverse identity",same(x.inverse.body,x.inverse.identity));
 ck("inverse counts",eq(iv.counts,{whole_creations:8,whole_preparation_pairs:1,positioned_preparation_changes:1,full_header_transforms:1,literal_helper_copies:4}));
 for(const o of iv.creation_pairs){ck("complete creation bytes "+o.kind,same(o.before,o.before_identity)&&same(o.after,o.after_identity));ck("exact creation target "+o.kind,o.before===""&&f.get(o.kind).body===o.after);}
 for(const o of iv.preparation_pairs){ck("whole preparation pair",same(o.before,o.before_identity)&&same(o.after,o.after_identity)&&o.after===s);ck("preparation forward and inverse",patch(o.before,o)===o.after&&patch(o.after,o,true)===o.before);}
 ck("whole header forward and inverse",patch(iv.header_transform.before,iv.header_transform)===iv.header_transform.after&&patch(iv.header_transform.after,iv.header_transform,true)===iv.header_transform.before);
 ck("header transform source/audit coupling",iv.header_transform.before===h&&iv.header_transform.after===ty.full_imported_header);
 for(const o of iv.literal_copies){const d=pins.get(o.donor_identity.computed_git_blob);ck("complete helper donor "+o.name,d&&same(d.body,o.donor_identity));ck("literal helper copy "+o.name,d.body.slice(o.donor_start,o.donor_start+o.text.length)===o.text&&s.slice(o.target_start,o.target_start+o.text.length)===o.text);}
 ck("exactly two new private physical proofs",(code(s).match(/^private theorem /gm)||[]).length-iv.literal_copies.length===2);

 const edges=x.sources.flatMap(o=>o.imports.filter(m=>m!=="Std").map(m=>({from:o.module,to:m}))),order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));
 ck("exact4-node4-edge closure",cl.project_nodes===4&&cl.project_edges===4&&eq(edges,cl.edges));
 ck("complete acyclic source order",order.size===4&&edges.every(e=>mods.has(e.to)&&order.get(e.to)<order.get(e.from)));
 ck("only new module needs new compilation",eq(cl.new_source_build_order,[api.target.module])&&cl.no_n2_or_n3_dependency===true);
 ck("no native/runtime/base authority",api.native===null&&api.runtime===null&&api.base_commit===null&&cl.native===null&&cl.runtime===null&&cl.base_commit===null);
 ck("actual260 future mapping only",api.actual_attachment.wrapper_source===null&&api.actual_attachment.original18_new_premises===0&&api.actual_attachment.parent_source==="1ae8fe8f27a509ce19ee44650ca6d1bda3c43083");
 ck("saved graph exact whole bytes",same(x.exploration.body,x.exploration.identity)&&x.exploration.identity.computed_git_blob==="fcbbd2d5a8183bcdd2a1ff07a1dc82cfa5e701f9");
 const graph=JSON.parse(x.exploration.body),read=JSON.parse(f.get("graph_read").body),layer=graph.layers.find(o=>o.depth===4);
 ck("recorded root filter only",eq(read.cases,graph.roots.filter(r=>r.bits[0]===0&&r.bits[1]===1).map(r=>({...r,survives_depth4:layer.surviving_masks.includes(r.mask),frontier_count:layer.counts[r.mask]}))));
 ck("recorded surviving masks2/18/34/50",eq(read.cases.filter(o=>o.survives_depth4).map(o=>o.mask),[2,18,34,50]));
 ck("stored inverse algorithms unexecuted",x.exploration.algorithm_execution===false&&x.no_new_enumeration===true);
 ck("no actual occurrence or wrapper claim",api.actual_attachment.qualification.includes("no actual wrapper")&&x.native_execution===false);
 return{schema:"p196-oldest-sb-four-edge-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,failed_count:0,scope:api.scope,graph:{nodes:4,edges:4},source:api.target.source,audit:api.target.audit,checks,qualification:"Static source/full32/interface/provenance/inverse checks and read-only comparison with the saved graph. No Lean, new enumeration, native/provider/ref action, actual occurrence or accepted-object transfer."};
}
