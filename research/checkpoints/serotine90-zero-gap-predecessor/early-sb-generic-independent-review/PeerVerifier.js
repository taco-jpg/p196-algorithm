"use strict";
function verifyEarlySbPeer(input){
 const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function c(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const ai=input.author_input,files=new Map(ai.files.map(x=>[x.kind,x])),s=files.get("source").body,a=files.get("audit").body,api=JSON.parse(files.get("api").body),types=JSON.parse(files.get("types").body),cl=JSON.parse(files.get("closure").body),iv=JSON.parse(ai.inverse.body),head=types.full_header;
 const ident=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256}),norm=x=>x.replace(/\s+/g," ").trim();
 for(const f of ai.files)c("whole artifact "+f.kind,same(id(f.body),ident(f)));
 for(const f of [...ai.sources,...ai.donors])c("whole source "+f.module,same(id(f.body),ident(f)));
 c("author input exact",same(id(JSON.stringify(ai,null,2)+"\n"),input.author_input_identity));
 c("author verifier exact",same(id(input.author_verifier.raw),input.author_verifier.identity));
 c("author133 result reproduced once",input.author_reproduction.exact===true&&input.author_reproduction.check_count===133&&same(input.author_reproduction.result_identity,input.author_checks.identity)&&same(id(input.author_checks.raw),input.author_checks.identity));
 c("full32 public source matches index",s===input.source.raw&&same(id(s),input.source.identity)&&input.source.identity.computed_git_blob==="33a66f183d07ce8a219b345ea4e3015cdb785efc");
 const expected=["w","v","u","q","t","W","V","U","Q","T","c","d","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","hc","hd","h0","h1","h2","h3","h4"];
 let got=[],p=head.indexOf("\n")+1;for(;;){while(p<head.length&&/\s/.test(head[p]))p++;if(head[p]!=="(")break;let start=++p,d=1;while(d&&p<head.length){if(head[p]==="(")d++;if(head[p]===")")d--;p++;}got.push(...head.slice(start,p-1).split(":")[0].trim().split(/\s+/));}
 c("exact32 argument order",same(got,expected)&&same(api.target.arguments,expected));
 c("no extra clock or orbit caller",!head.includes("carry")&&!head.includes("orbit")&&!head.includes("Canonical"));
 c("target width6 and bit bounds",head.includes("(hT : 6 ≤ T) (hc : c ≤ 1) (hd : d ≤ 1)"));
 c("all five correlated target columns",head.includes("(h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 15)")&&head.includes("(h3 : t 3 = 6+9*c) (h4 : t 4 = 4+9*d)"));
 c("only c=d=0 result",head.endsWith("c = 0 ∧ d = 0"));
 c("complete source header",s.includes(head+" := by"));
 c("complete imported header",types.full_imported_header===head.replace(/^theorem\s+\S+/,"example")&&a.includes(types.full_imported_header+" := by"));
 c("all32 imported arguments",norm(a).includes("exact @"+api.target.endpoint+" "+expected.join(" ")));
 c("both public prints",s.includes("#print axioms four_incoming_ten_four_fifteen_bits_zero")&&a.includes("#print axioms "+api.target.endpoint));
 const spans=[
 ["first nongrowth","have hqNG := ten_four_fifteen_nongrowth q Q hq (by omega) qOut0 qOut1 qOut2"],
 ["second nongrowth exact accepted25137","(growing_five_two_impossible u U hu (by omega) hG uOut0 uOut1)"],
 ["genuine two-edge M3","two_incoming_two_eleven_clock w v W V hw hv hWV hwv"],
 ["q fourth correlation","q 3 = 13+4*c"],
 ["q fifth correlation","q 4 = 1+10*c+5*d"],
 ["u fourth correlation","u 3 = 6+2*c"],
 ["u fifth correlation","u 4 = 10+5*c+3*d"],
 ["v fourth correlation","v 3 = 12+c"],
 ["v actual low5","have hvLo5 : carry v 5 = 1 := by omega"],
 ["correlated actual fifth","have hCorrelatedFifth : 2*v 4 + carry v (V-5) = 29+5*c+3*d := by omega"],
 ["growing input room","have hWRoom : 5 ≤ W := by omega"],
 ["paired predecessor second","w 2 = 7+9*carry w (W-2) ∧ carry w 3 = carry w (W-2)"],
 ["paired predecessor third","w 3 = 5+c+9*carry w (W-3)"],
 ["actual delayed bound","(w 3 + carry w (W-4)) % 10 ≤ 6+c"],
 ["ordinary digit bound","Nat.mod_lt (w 4 + carry w 4) (by decide : 0 < 10)"],
 ["final fifth bound","have hFifthBound : v 4 ≤ 15+c := by"],
 ["same w to v fifth","have hOut4 := hwv 4 (by omega)"],
 ["conclude both bits","have hcZero : c = 0 := by omega\n  exact ⟨hcZero, by omega⟩"]
 ];for(const [n,z] of spans)c(n,s.includes(z));
 for(const eq of ["Q = T","U = Q","V = U"])c("actual NG width "+eq,s.includes(eq+" := by"));
 c("both actual M3 port alternatives",s.includes("rcases hwPorts with ⟨hW1, hLow2, _hHigh1⟩ | ⟨hW1, hLow2, _hHigh1⟩"));
 for(const bit of [0,1])c("physical growing bound port "+bit,s.includes("growing_fifth_bound_from_actual_ports w W "+bit+" c")&&s.includes("hw hWRoom hwG (by decide) hc hW1 hLow2 wOut2 wOut3"));
 const cells=[["q",0],["q",1],["q",2],["q",3],["q",4],["u",0],["u",1],["u",2],["u",3],["u",4],["v",2],["v",3],["v",4]];
 for(const [row,j] of cells){const n=row+j;c("normalized specialized cell "+n,s.includes("simp only [Nat.reduceAdd] at "+n+"LoB "+n+"HiB "+n+"Low "+n+"High "+n+"Emit"));}
 c("Std compatible proof forms",!s.includes("by_contra")&&!/\b(sorry|admit|native_decide|axiom)\b/.test(s));
 const fixed=[{c:0,d:0,v:14,h:1,bound:15},{c:0,d:1,v:16,h:0,bound:15},{c:1,d:0,v:17,h:0,bound:16},{c:1,d:1,v:18,h:1,bound:16}];
 for(const r of fixed){c("fixed fifth equation "+r.c+r.d,2*r.v+r.h===29+5*r.c+3*r.d);c("fixed bound filters exactly00 "+r.c+r.d,(r.v<=r.bound)===(r.c===0&&r.d===0));}
 c("whole inverse identity",same(id(ai.inverse.body),ai.inverse.identity));
 for(const pair of iv.creation_pairs)c("whole creation "+pair.kind,pair.before===""&&pair.after===files.get(pair.kind).body&&same(id(pair.after),pair.after_identity));
 for(const pair of iv.preparation_pairs){c("prep forward",pair.before.slice(0,pair.position)+pair.new+pair.before.slice(pair.position+pair.old.length)===pair.after);c("prep inverse",pair.after.slice(0,pair.position)+pair.old+pair.after.slice(pair.position+pair.new.length)===pair.before);}
 const h=iv.header_transform;c("complete header transform",h.before.slice(0,h.position)+h.new+h.before.slice(h.position+h.old.length)===h.after&&h.before===head&&h.after===types.full_imported_header);
 const donors=new Map([...ai.sources,...ai.donors].map(x=>[x.computed_git_blob,x]));
 for(const copy of iv.literal_copies)c("literal helper "+copy.name,donors.get(copy.donor_identity.computed_git_blob).body.slice(copy.donor_start,copy.donor_start+copy.text.length)===copy.text&&s.slice(copy.target_start,copy.target_start+copy.text.length)===copy.text);
 c("only accepted source cone4/4",cl.project_nodes===4&&cl.project_edges===4&&cl.no_n2_or_n3_dependency===true&&ai.sources.length===4);
 const pins=ai.sources.map(x=>x.computed_git_blob);for(const pin of ["8a865176625283648a8a20dd2411ed77670eb0a2","25137efc804f29b5b1fdb1571764fd975dac8db3","5207a3b59edc247497c92b80195729de356335ed"])c("retained exact supplier "+pin,pins.includes(pin));
 c("no new graph enumeration",ai.no_new_enumeration===true&&ai.exploration.algorithm_execution===false);
 c("native runtime base unbound",api.native===null&&api.runtime===null&&api.base_commit===null&&ai.native_execution===false);
 return {schema:"p196-early-sb-independent-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,source:input.source.identity,audit:input.audit.identity,full_arguments:32,project_nodes:4,project_edges:4,author133_exact_once:true,native_execution:false,graph_algorithms:false,qualification:"Independent complete source/API/math/inverse reading and saved-source checks. No Lean compilation, accepted proof replay or actual occurrence claim."};
}
