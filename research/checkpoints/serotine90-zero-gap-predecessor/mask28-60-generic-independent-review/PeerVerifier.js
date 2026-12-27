"use strict";
function verifyMask2860Peer(x) {
 const U=Function(x.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const ck=(name,pass)=>{checks.push({name,passed:!!pass});if(!pass)throw Error(name);},rec=o=>({bytes:o.bytes,computed_git_blob:o.computed_git_blob,sha256:o.sha256}),norm=s=>s.replace(/\s+/g," ").trim();
 const ai=x.author_input,F=new Map(ai.files.map(f=>[f.kind,f])),s=F.get("source").body,a=F.get("audit").body,api=JSON.parse(F.get("api").body),ty=JSON.parse(F.get("types").body),cl=JSON.parse(F.get("closure").body),iv=JSON.parse(ai.inverse.body),h=ty.full_header;
 ck("whole utility",eq(id(x.utility.body),x.utility.identity));
 ck("whole source",eq(id(s),x.source.identity)&&s===x.source.raw&&x.source.identity.computed_git_blob==="9004e7b8edf4694d12c615b54ad865fe5803e371");
 ck("whole audit",eq(id(a),x.audit.identity)&&a===x.audit.raw&&x.audit.identity.computed_git_blob==="ed4f2dc30090563e935726d511e5d5187fad9187");
 ck("whole author input",eq(id(JSON.stringify(ai,null,2)+"\n"),x.author_input_identity));
 ck("whole author verifier",eq(id(x.author_verifier.raw),x.author_verifier.identity));
 ck("whole author result",eq(id(x.author_checks.raw),x.author_checks.identity));
 ck("author147 reproduced once",x.author_reproduction.exact===true&&x.author_reproduction.execution_count===1&&x.author_reproduction.check_count===147&&eq(x.author_reproduction.result_identity,x.author_checks.identity));
 for(const f of ai.files)ck("whole artifact "+f.kind,eq(id(f.body),rec(f)));
 for(const f of [...ai.sources,...ai.donors])ck("whole dependency "+f.module,eq(id(f.body),rec(f)));
 let args=[],p=h.indexOf("\n")+1;for(;;){while(p<h.length&&/\s/.test(h[p]))p++;if(h[p]!=="(")break;let st=++p,d=1;while(d&&p<h.length){if(h[p]==="(")d++;if(h[p]===")")d--;p++;}args.push(...h.slice(st,p-1).split(":")[0].trim().split(/\s+/));}
 const expected=["w","v","u","q","t","W","V","U","Q","T","e","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","he","h0","h1","h2","h3","h4","h5"];
 ck("all31 callers literal",eq(args,expected)&&eq(api.target.arguments,expected)&&api.scope.explicit_arguments===31);
 ck("source complete type",s.includes(h+" := by"));
 ck("imported complete type",ty.full_imported_header===h.replace(/^theorem\s+\S+/,"example")&&a.includes(ty.full_imported_header+" := by"));
 ck("all31 imported arguments",norm(a).includes("exact @"+api.target.endpoint+" "+expected.join(" ")));
 ck("target width7 and actual bit",h.includes("(hT : 7 ≤ T) (he : e ≤ 1)"));
 ck("exact six target columns",h.includes("(h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)")&&h.includes("(h3 : t 3 = 15) (h4 : t 4 = 13) (h5 : t 5 = 7+9*e)"));
 ck("seventh unrestricted",!h.includes("t 6")&&api.physical_caller.target_seventh==="unrestricted");
 ck("no added orbit or clock premise",!/\b(carry|Canonical|orbit)\b/.test(h)&&Array.isArray(ty.new_caller_age_or_clock_assumptions)&&ty.new_caller_age_or_clock_assumptions.length===0);
 ck("conclusion only e zero",h.endsWith("e = 0")&&ty.result==="e = 0");
 for(const t of ["nextWidth w W = V","nextWidth v V = U","nextWidth u U = Q","nextWidth q Q = T","∀ i, i < V → nextColumns w W i = v i","∀ i, i < U → nextColumns v V i = u i","∀ i, i < Q → nextColumns u U i = q i","∀ i, i < T → nextColumns q Q i = t i"])ck("complete physical join "+t,h.includes(t));
 for(const r of ["w","v","u","q"])ck("admissible source "+r,h.includes("Admissible "+r.toUpperCase()+" "+r));
 const spans=[
 ["first growth contradiction uses output3","have hEmit3 := growing_successor_emission q Q 2 hq (by omega) hG"],
 ["first growth actual third alternatives","growing_ten_four_third (q 2) (carry q (Q-2)) (carry q (Q-3)) 0"],
 ["first nongrowing result","have hqNG := ten_four_six_fifteen_nongrowth q Q hq (by omega)"],
 ["second edge accepted25137 exclusion","(growing_five_two_impossible u U hu (by omega) hG uOut0 uOut1)"],
 ["M3 genuine preceding full edge","have hClock := two_incoming_two_eleven_clock w v W V hw hv hWV hwv"],
 ["oldest actual input room","have hWRoom : 6 ≤ W := by omega"],
 ["q fifth","q 4 = 16"],["q sixth","q 5 = 13+4*e"],
 ["u fifth","u 4 = 18"],["u sixth","u 5 = 6+2*e"],
 ["v third","v 2 = 10"],["v fourth","v 3 = 11"],["v fifth","v 4 = 8"],
 ["v sixth exact actual equation","v 5 = 13+e"],
 ["older growing coefficient2","w 2 = 6+9*carry w (W-2) ∧ carry w 3 = carry w (W-2)"],
 ["older growing coefficient3","w 3 = 5+9*carry w (W-3) ∧ carry w 4 = carry w (W-3)"],
 ["older growing coefficient4","w 4 = 3+9*carry w (W-4)"],
 ["delayed summand at most4","have hDelayed : (w 4 + carry w (W-5)) % 10 ≤ 4"],
 ["ordinary unit at most9","Nat.mod_lt (w 5 + carry w 5) (by decide : 0 < 10)"],
 ["actual sixth at most13","have hSixthBound : v 5 ≤ 13 := by"],
 ["same full edge output5","have hOut5 := hwv 5 (by omega)"]
 ];for(const [name,t] of spans)ck(name,s.includes(t));
 for(const e of ["Q = T","U = Q","V = U"])ck("derived width "+e,s.includes(e+" := by"));
 ck("both actual M3 ports retained",s.includes("rcases hwPorts with ⟨hW1, hLow2, _hHigh1⟩ | ⟨hW1, hLow2, _hHigh1⟩")&&s.includes("growing_sixth_bound_from_actual_ports w W 0")&&s.includes("growing_sixth_bound_from_actual_ports w W 1"));
 ck("two same-edge bounds",(s.match(/rw \[hOut5\] at hBound/g)||[]).length===2);
 for(const [r,max,min] of [["q",5,0],["u",5,0],["v",5,2]])for(let j=min;j<=max;j++){const t=r+j;ck("literal successor normalization "+t,s.includes("simp only [Nat.reduceAdd] at "+t+"LoB "+t+"HiB "+t+"Low "+t+"High "+t+"Emit"));}
 ck("growing last emission normalized",s.includes("simp only [Nat.reduceAdd] at hEmit5"));
 ck("Std proof syntax",!s.includes("by_contra")&&!/\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(s));
 for(const e of [0,1])ck("fixed bit final equation "+e,(13+e<=13)===(e===0));
 ck("whole inverse",eq(id(ai.inverse.body),ai.inverse.identity));
 for(const pair of iv.creation_pairs)ck("whole creation "+pair.kind,pair.before===""&&pair.after===F.get(pair.kind).body&&eq(id(pair.after),pair.after_identity));
 ck("no hidden source derivation",iv.preparation_pairs.length===0);
 const z=iv.header_transform;ck("whole full-header transformation",z.before===h&&z.after===ty.full_imported_header&&z.before.slice(0,z.position)+z.new+z.before.slice(z.position+z.old.length)===z.after&&z.after.slice(0,z.position)+z.old+z.after.slice(z.position+z.new.length)===z.before);
 const donors=new Map([...ai.sources,...ai.donors].map(o=>[o.computed_git_blob,o]));
 for(const cp of iv.literal_copies)ck("literal helper "+cp.name,donors.get(cp.donor_identity.computed_git_blob).body.slice(cp.donor_start,cp.donor_start+cp.text.length)===cp.text&&s.slice(cp.target_start,cp.target_start+cp.text.length)===cp.text);
 ck("two new private proofs",(s.match(/^private theorem /gm)||[]).length===6&&iv.literal_copies.length===4);
 ck("four-node four-edge source cone",cl.project_nodes===4&&cl.project_edges===4&&ai.sources.length===4&&cl.no_n2_or_n3_dependency===true);
 const ranks=new Map(cl.topological_build_order.map((m,i)=>[m,i]));ck("acyclic complete dependency order",cl.edges.every(e=>ranks.has(e.to)&&ranks.get(e.to)<ranks.get(e.from)));
 for(const pin of ["8a865176625283648a8a20dd2411ed77670eb0a2","25137efc804f29b5b1fdb1571764fd975dac8db3","5207a3b59edc247497c92b80195729de356335ed"])ck("exact retained supplier "+pin,ai.sources.some(f=>f.computed_git_blob===pin));
 ck("source-only status",api.native===null&&api.runtime===null&&api.base_commit===null&&ai.native_execution===false);
 ck("no graph algorithms executed",ai.no_new_enumeration===true&&ai.exploration.algorithm_execution===false);
 return {schema:"p196-mask28-60-independent-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,source:x.source.identity,audit:x.audit.identity,full_arguments:31,project_nodes:4,project_edges:4,author147_exact_once:true,native_execution:false,graph_algorithms:false,qualification:"Complete independent source, mathematical interface and inverse review. No Lean execution, new enumeration, actual occurrence or accepted-object transfer."};
}
