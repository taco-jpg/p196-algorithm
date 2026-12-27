function rightSpine(s){
  function outer(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(!d){end=i;break;}}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
  function topAt(s,ch){let p=0,b=0,k=0;for(let i=0;i<s.length;i++){const c=s[i];if(c==="(")p++;else if(c===")")p--;else if(c==="[")b++;else if(c==="]")b--;else if(c==="{")k++;else if(c==="}")k--;else if(c===ch&&!p&&!b&&!k)return i;}return -1;}
  function existsBinders(s){const result=[];s=s.trim();if(s[0]!=="("){const a=s.indexOf(":");if(a<0)throw Error("exists type");return s.slice(0,a).trim().split(/\s+/).map(name=>({kind:"witness",name,type:s.slice(a+1).trim()}));}let d=0,start;for(let i=0;i<s.length;i++){if(s[i]==="("){if(!d)start=i+1;d++;}else if(s[i]===")"){d--;if(!d){const z=s.slice(start,i),a=z.indexOf(":");if(a<0)throw Error("exists group");for(const name of z.slice(0,a).trim().split(/\s+/))result.push({kind:"witness",name,type:z.slice(a+1).trim()});}}}return result;}
  s=outer(s);
  if(s.startsWith("∃ ")){const c=topAt(s,",");if(c<0)throw Error("exists comma");return [...existsBinders(s.slice(2,c)),...rightSpine(s.slice(c+1))];}
  const c=topAt(s,"∧");if(c<0)return[{kind:"fact",type:s}];
  return [{kind:"fact",type:s.slice(0,c).trim()},...rightSpine(s.slice(c+1))];
}
"use strict";
function verifyActualFirst00SecondIncomingIndependent(input){
  const P=JSON.parse(input.author_input.raw),U=Function(P.byte_utility.raw+";return P196RawDataBytes;")();
  const checks=[];
  function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error("FAIL: "+name);}
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const idok=(s,e)=>eq(id(s),e);
  const count=(s,t)=>s.split(t).length-1,norm=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
  function header(s,name){const mark="theorem "+name+"\n",at=s.indexOf(mark),end=s.indexOf(" := by",at);if(at<0||end<0||count(s,mark)!==1)throw Error("header "+name);return s.slice(at,end);}
  function parts(h){let p=0,b=0;for(let i=h.indexOf("\n");i<h.length;i++){const c=h[i];if(c==="(")p++;else if(c===")")p--;else if(c==="[")b++;else if(c==="]")b--;else if(c===":"&&!p&&!b)return{caller:h.slice(h.indexOf("\n"),i),result:h.slice(i+1)};}throw Error("caller");}
  function binders(c){const out=[];let d=0,start;for(let i=0;i<c.length;i++){if(c[i]==="("){if(!d)start=i+1;d++;}else if(c[i]===")"){d--;if(!d){const g=c.slice(start,i),at=g.indexOf(":");if(at<0)throw Error("binder");for(const name of g.slice(0,at).trim().split(/\s+/))out.push({name,type:g.slice(at+1).trim()});}}}if(d)throw Error("binder balance");return out;}
  function tuple(s,pre){const lines=s.split("\n").filter(l=>l.trim().startsWith(pre));if(lines.length!==1)throw Error("tuple "+pre);const l=lines[0];return l.slice(l.indexOf("⟨")+1,l.lastIndexOf("⟩")).split(",").map(x=>x.trim());}
  function step(s,t){if(s.slice(t.position,t.position+t.old.length)!==t.old)throw Error("position");return s.slice(0,t.position)+t.new+s.slice(t.position+t.old.length);}
  function codeOnly(s){let depth=0,line=false,str=false,escape=false,out="";for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}if(c==='"'){str=true;out+=c;}else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}else out+=c;}if(depth||str)throw Error("lexical boundary");return out;}
  ck("independent complete input schema",input.schema==="p196-first00-second-incoming-independent-input-v1");
  ck("exact complete author input",idok(input.author_input.raw,input.author_input.identity)&&input.author_input.identity.computed_git_blob==="3b9d977e0c27b55a8d0a24159e4f75110e85dc44");
  ck("exact pinned byte utility",idok(P.byte_utility.raw,P.byte_utility.identity)&&P.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  for(const k of ["author_index","author_verifier","author_checks","author_notes","parent191_peer","generic10_peer","generic10_source_evidence"])ck("complete supplied record "+k,idok(input[k].raw,input[k].identity));
  ck("selected author index",input.author_index.identity.computed_git_blob==="68eeaa8dd442d58e1f7510842ddb3231021564cd");
  ck("existing191 peer selected without rerun",input.parent191_peer.identity.computed_git_blob==="7e46c1d115ff0c7e82e7042eb8c613505ea2cee4");
  ck("existing generic10 peer selected without rerun",input.generic10_peer.identity.computed_git_blob==="d5816cbf329fb3b09c7a5b3eee495c83d56ea70b");
  ck("author249 prior exact reproduction",input.author_reproduction.status==="PASS_EXACT_ONCE"&&input.author_reproduction.checks===249&&eq(input.author_reproduction.identity,input.author_checks.identity)&&JSON.parse(input.author_checks.raw).checks_passed===249);
  const byModule=new Map(P.sources.map(s=>[s.module,s])),byHash=new Map(P.sources.map(s=>[s.computed_git_blob,s]));
  ck("56 unique complete selected source bodies",P.sources.length===56&&byModule.size===56&&byHash.size===56);
  for(const s of P.sources){ck("literal complete source "+s.module,idok(s.body,{bytes:s.bytes,computed_git_blob:s.computed_git_blob,sha256:s.sha256}));ck("exact source imports "+s.module,eq(imports(s.body),s.imports));}
  const af=new Map(P.artifacts.map(a=>[a.role,a])),pathMap=new Map(P.artifacts.map(a=>[a.path,a]));
  ck("five exact selected artifacts",P.artifacts.length===5&&pathMap.size===5&&P.artifacts.every(a=>idok(a.body,a.identity)));
  const api=JSON.parse(af.get("api").body),types=JSON.parse(af.get("types").body),cl=JSON.parse(af.get("closure").body),target=api.targets[0];
  const s=byHash.get("c8ab2eafab23493f93be019a4c9ab0b71024927b").body,par=byHash.get("232dd69b574ef12e153fe33726964e8eb8386054").body,donor=byHash.get("2223b362e1f991ccdac5739ddadc6d3596aa68c7").body,generic=byHash.get("7f02c829845d8689d43cb945b260cedc7d312fee").body,m3=byHash.get("5207a3b59edc247497c92b80195729de356335ed").body,f=byHash.get("8a865176625283648a8a20dd2411ed77670eb0a2").body,aud=af.get("full_imported_audit").body;
  const name="original88_retained_oldest_first_zero_second_incoming_profile",pn="original88_retained_oldest_first_zero_incoming_profile",h=header(s,name),ph=header(par,pn),sp=parts(h),psp=parts(ph),bs=binders(sp.caller);
  ck("one new full18 endpoint",api.modules===1&&api.full_endpoints===1&&api.explicit_arguments===18&&api.targets.length===1&&target.arity===18);
  ck("exact source and full18 audit identities",idok(s,target.source)&&idok(aud,target.audit)&&target.source.computed_git_blob==="c8ab2eafab23493f93be019a4c9ab0b71024927b"&&target.audit.computed_git_blob==="0280867a6836d21a3ea80826dae2ec67dede0e77");
  ck("public full18 header exact",target.full_public_header===h);
  ck("all18 original caller arguments unchanged",sp.caller===psp.caller&&bs.length===18&&eq(bs.map(b=>[b.name,norm(b.type)]),target.explicit_arguments.map(b=>[b.name,norm(b.type)])));
  ck("complete imported header derived only by name replacement",target.full_imported_header===h.replace("theorem "+name,"example")&&count(aud,target.full_imported_header+" := by")===1);
  ck("complete imported application",aud.includes("exact @"+target.endpoint+"\n    "+bs.map(b=>b.name).join(" ")));
  ck("complete public types literal",types.types.length===1&&types.types[0].full_public_header===h&&types.types[0].full_imported_header===target.full_imported_header&&eq(types.types[0].explicit_arguments,target.explicit_arguments));
  ck("exact endpoint axioms requested",s.includes("#print axioms "+name)&&aud.includes("#print axioms "+target.endpoint));
  const renamed=ph.replace("theorem "+pn,"theorem "+name);let left=0;while(left<renamed.length&&renamed[left]===h[left])left++;let right=0;while(right<renamed.length-left&&renamed[renamed.length-1-right]===h[h.length-1-right])right++;const oldSpan=renamed.slice(left,renamed.length-right),extension=h.slice(left,h.length-right);
  ck("whole191 result retained in one insertion",oldSpan===""&&renamed.slice(0,left)+extension+renamed.slice(left)===h&&extension.startsWith(" ∧\n"));
  const oldTerms=tuple(par,"exact ⟨hPrior, hAge, hFirst,"),newTerms=tuple(s,"exact ⟨hPrior, hAge, hFirst,"),extracted=tuple(s,"obtain ⟨d, hRetained001");
  ck("three outer blocks and all191 constructor terms retained",oldTerms.length===194&&newTerms.length===217&&eq(newTerms.slice(0,194),oldTerms)&&eq(extracted,oldTerms.slice(3)));
  const extras=["r","R","s","S","hrCan","hrAdm","hrWidth","hrJoin","hsCan","hsAdm","hsWidth","hsJoin","hRLarge","hSLarge","hRZ","hSR","hrNG","hsG","hClock","hRSeven","hRCoefficients","hRLowEight","hRHighEight"];
  ck("only23 exact added constructor terms",eq(newTerms.slice(194),extras));
  const oldSpine=rightSpine(psp.result),newSpine=rightSpine(sp.result);
  ck("complete typed result spine matches all constructors",oldSpine.length===194&&newSpine.length===217&&eq(newSpine.slice(0,194),oldSpine));
  const witnesses=newSpine.filter(x=>x.kind==="witness");
  ck("same16 witnesses plus exactly4 new witnesses",witnesses.length===20&&eq(witnesses.map(w=>w.name),["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z","r","R","s","S"]));
  const typed=new Map(newTerms.map((n,i)=>[n,newSpine[i]]));
  const expectedFacts={
    hRetained158:"110 ≤ t",hRetained167:"23 ≤ U",hRetained168:"7 ≤ U",
    hRetained175:"Canonical (orbit 196 (t-23)) z Z",
    hRetained176:"Admissible Z (columnSum z Z)",
    hRetained177:"nextWidth (columnSum z Z) Z = U",
    hRetained178:"(∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j)",
    hRetained180:"Z = U",
    hrCan:"Canonical (orbit 196 (t-24)) r R",hrAdm:"Admissible R (columnSum r R)",
    hrWidth:"nextWidth (columnSum r R) R = Z",
    hrJoin:"(∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j)",
    hsCan:"Canonical (orbit 196 (t-25)) s S",hsAdm:"Admissible S (columnSum s S)",
    hsWidth:"nextWidth (columnSum s S) S = R",
    hsJoin:"(∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j)",
    hRLarge:"23 ≤ R",hSLarge:"22 ≤ S",hRZ:"R = Z",hSR:"S+1 = R",
    hrNG:"carry (columnSum r R) R = 0",hsG:"carry (columnSum s S) S = 1",
    hClock:"TwoElevenIncomingClockProfile (columnSum s S) (columnSum r R) S R",
    hRSeven:"7 ≤ R",
    hZCoefficients:"[columnSum z Z 0,columnSum z Z 1,columnSum z Z 2, columnSum z Z 3,columnSum z Z 4,columnSum z Z 5,columnSum z Z 6] = [2,11,1,6,2,4,12]",
    hRCoefficients:"[columnSum r R 0,columnSum r R 1,columnSum r R 2, columnSum r R 3,columnSum r R 4,columnSum r R 5,columnSum r R 6] = [1,5,10,12,10,11,15]",
    hRLowEight:"[carry (columnSum r R) 0,carry (columnSum r R) 1, carry (columnSum r R) 2,carry (columnSum r R) 3, carry (columnSum r R) 4,carry (columnSum r R) 5, carry (columnSum r R) 6,carry (columnSum r R) 7] = [0,0,0,1,1,1,1,1]",
    hRHighEight:"[carry (columnSum r R) R,carry (columnSum r R) (R-1), carry (columnSum r R) (R-2),carry (columnSum r R) (R-3), carry (columnSum r R) (R-4),carry (columnSum r R) (R-5), carry (columnSum r R) (R-6),carry (columnSum r R) (R-7)] = [0,0,1,1,1,1,1,1]"
  };
  for(const [name,expected]of Object.entries(expectedFacts))ck("typed constructor projection "+name,typed.has(name)&&typed.get(name).kind==="fact"&&norm(typed.get(name).type)===norm(expected));
  for(const [name,type]of [["r","Nat → Nat"],["R","Nat"],["s","Nat → Nat"],["S","Nat"]])ck("new typed witness "+name,typed.get(name).kind==="witness"&&typed.get(name).name===name&&typed.get(name).type===type);
  ck("same parent endpoint called once",count(s,"ZeroGapOriginal88OldestFirstZeroIncomingProfile."+pn)===1&&s.includes("t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
  const helperStart="private theorem canonical_step_pair_predecessor",hs=s.indexOf(helperStart),he=s.indexOf("\ntheorem "+name,hs),helper=s.slice(hs,he),ds=donor.indexOf(helperStart),de=donor.indexOf("\ntheorem original88_",ds),donorHelper=donor.slice(ds,de);
  ck("entire canonical predecessor helper literal2223",helper===donorHelper);
  ck("helper retains existing target row through full join",helper.includes("(hd : Canonical (step n) d L)")&&helper.includes("nextWidth (columnSum a V) V = L")&&helper.includes("(∀ i, i < L → columnSum d L i =\n        nextColumns (columnSum a V) V i)"));
  ck("helper uses accepted canonical and representation interfaces",helper.includes("DecimalDigits.canonical_exists n hn")&&helper.includes("NormalizationBridge.canonical_admissible n a V ha")&&helper.includes("FoldedDecimal.representation_next")&&helper.includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&helper.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums"));
  ck("Foundation orbit addition interface exact",f.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b := by"));
  ck("Foundation positivity interface exact",f.includes("theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) :\n    0 < Lychrel196.orbit n k := by"));
  ck("late time comes from retained fact158",s.includes("have hLate : 110 ≤ t := hRetained158"));
  ck("physical target width23 derived from SAME Z=U",s.includes("have hZLarge : 23 ≤ Z := by omega")&&typed.get("hRetained180").type==="Z = U"&&typed.get("hRetained167").type==="23 ≤ U");
  for(const [tag,earlier,later,targetRow,targetW,canonicalProof,joinProof,newRow,newWidth]of [
    ["R",24,23,"z","Z","hRetained175","hzr","r","R"],
    ["S",25,24,"r","R","hrCan","hrs","s","S"]
  ]){
    ck("exact nontruncated time"+tag,s.includes("have hTime"+tag+" : (t-"+earlier+")+1 = t-"+later+" := by omega"));
    ck("actual orbit edge"+tag,s.includes("have hStep"+tag+" : step (orbit 196 (t-"+earlier+")) = orbit 196 (t-"+later+") := by")&&s.includes("(LychrelCertificates.orbit_add 196 (t-"+earlier+") 1).symm")&&s.includes("simpa only [hTime"+tag+"] using h"));
    ck("same canonical target transported"+tag,s.includes("Canonical (step (orbit 196 (t-"+earlier+"))) "+targetRow+" "+targetW+" := by\n    rw [hStep"+tag+"]\n    exact "+canonicalProof));
    ck("positive actual predecessor"+tag,s.includes("canonical_step_pair_predecessor (orbit 196 (t-"+earlier+")) "+targetRow+" "+targetW)&&s.includes("(DecimalDigits.orbit_positive 196 (by decide) (t-"+earlier+"))"));
    ck("full physical join orientation"+tag,s.includes("nextColumns (columnSum "+newRow+" "+newWidth+") "+newWidth+" j = columnSum "+targetRow+" "+targetW+" j := by\n    intro j hj\n    exact ("+joinProof+" j hj).symm"));
  }
  ck("exact target-width input obtained from first predecessor width",s.includes("have hOutWidth : 7 ≤ nextWidth (columnSum r R) R := by\n    rw [hrWidth]\n    omega"));
  ck("all seven output cells transported from the same z",Array.from({length:7},(_,j)=>"hrJoin "+j+" (by omega)").every(k=>s.includes(k))&&s.includes("    exact hZCoefficients"));
  ck("new generic10 called once on SAME s and r",count(s,"two_incoming_two_eleven_one_six_two_four_twelve_profile")===1&&s.includes("(columnSum s S) (columnSum r R) S R\n      hsAdm hrAdm hsWidth hsJoin hOutWidth hrHead"));
  ck("whole generic result retained",s.includes("obtain ⟨hClock,hRSeven,hRCoefficients,hRLowEight,hRHighEight⟩ := hIncoming")&&newTerms.includes("hClock"));
  ck("clock growth width projections correct",s.includes("have hSR : S+1 = R := hClock.2.2.1")&&s.includes("have hsG : carry (columnSum s S) S = 1 := hClock.2.2.2.1")&&s.includes("have hrNG : carry (columnSum r R) R = 0 := hClock.2.2.2.2.1")&&m3.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
  ck("nongrowing r yields SAME widthZ",s.includes("have hRZ : R = Z := by\n    simpa only [nextWidth, if_pos hrNG] using hrWidth"));
  ck("retained widths yield R23 and S22",s.includes("have hRLarge : 23 ≤ R := by omega\n  have hSLarge : 22 ≤ S := by omega"));
  ck("no new original caller guard",api.extension.new_caller_premises===0&&bs.map(x=>x.name).join(" ")==="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne");
  ck("exact reused generic audit",idok(P.generic_audit.raw,P.generic_audit.identity)&&P.generic_audit.identity.computed_git_blob==="be71d478c99c17e462d083141c6da5f416c3cbfd");
  ck("generic source matches reviewed84 source",idok(generic,P.generic_source_identity)&&P.generic_source_identity.computed_git_blob==="7f02c829845d8689d43cb945b260cedc7d312fee"&&JSON.parse(input.generic10_peer.raw).source.computed_git_blob===P.generic_source_identity.computed_git_blob);
  ck("canonical helper alone is private",[...codeOnly(s).matchAll(/^private theorem /gm)].length===1&&[...codeOnly(s).matchAll(/^theorem /gm)].length===1);
  ck("balanced source with no unchecked proof mechanism",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b/.test(codeOnly(s)));
  ck("all ordinary source options explicit",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(k=>count(s,k)===1));
  ck("complete source inverse authenticated",idok(P.inverse.raw,P.inverse.identity)&&P.inverse.identity.computed_git_blob==="4901e909c8cd671dcce4e055a22c83135b5a04f6");
  const inv=JSON.parse(P.inverse.raw);
  ck("five creations four header-constructor transformations",inv.creation_pairs.length===5&&inv.transforms.length===4);
  for(const p of inv.creation_pairs)ck("complete creation inverse "+p.path,p.before===""&&idok(p.before,p.before_identity)&&idok(p.after,p.after_identity)&&step(p.before,p.forward)===p.after&&step(p.after,p.inverse)===p.before&&pathMap.get(p.path).body===p.after);
  for(const t of inv.transforms)ck("exact header constructor inverse "+t.name,idok(t.before,t.before_identity)&&idok(t.after,t.after_identity)&&step(t.before,t)===t.after&&step(t.after,t.inverse)===t.before);
  ck("inverse binds real parent and current public headers",inv.transforms[0].before===ph&&inv.transforms[1].after===h);
  ck("inverse binds real old and current constructor lines",eq(tuple(inv.transforms[3].before,"exact ⟨hPrior, hAge, hFirst,"),oldTerms)&&eq(tuple(inv.transforms[3].after,"exact ⟨hPrior, hAge, hFirst,"),newTerms));
  ck("inverse literal helper exact and unchanged",inv.canonical_helper.complete_body===helper&&idok(helper,inv.canonical_helper.identity)&&inv.canonical_helper.byte_exact===true&&inv.canonical_helper.donor_source==="2223b362e1f991ccdac5739ddadc6d3596aa68c7");
  ck("inverse pins frozen supplier without edits",eq(inv.unchanged_supplier.source,P.generic_source_identity)&&eq(inv.unchanged_supplier.audit,P.generic_audit.identity)&&inv.unchanged_supplier.source_body_unchanged===true&&inv.unchanged_supplier.audit_body_unchanged===true);
  const edgeKey=e=>e.from+" -> "+e.to,derived=[],external=new Set();
  for(const z of P.sources)for(const im of imports(z.body)){if(byModule.has(im))derived.push({from:z.module,to:im});else external.add(im);}
  ck("full56-node83-edge graph exact",cl.node_count===56&&cl.edge_count===83&&cl.nodes.length===56&&derived.length===83&&eq(derived.map(edgeKey).sort(),cl.edges.map(edgeKey).sort()));
  ck("graph nodes match complete selected source records",cl.nodes.every(n=>byModule.has(n.module)&&idok(byModule.get(n.module).body,n.source)&&eq(n.imports,imports(byModule.get(n.module).body))));
  ck("only Std external import",eq([...external].sort(),["Std"])&&eq(cl.external_imports,["Std"]));
  const order=new Map(cl.topological_order.map((n,i)=>[n,i]));
  ck("complete acyclic source order",order.size===56&&cl.topological_order.length===56&&P.sources.every(s=>order.has(s.module))&&derived.every(e=>order.get(e.to)<order.get(e.from)));
  const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const z of imports(byModule.get(n).body))if(byModule.has(z))visit(z);}visit(target.module);
  ck("entire graph reachable from new actual root",seen.size===56&&cl.root===target.module);
  ck("prior dependency source choices retained",byHash.has("d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd")&&byHash.has("829795348d9a806c05d88c48f8745f137b978ae3")&&byHash.has("aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"));
  ck("new acceptance remains null",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.reused_generic.native_result===null&&cl.native===null&&cl.base===null);
  const idx=JSON.parse(input.author_index.raw);
  ck("final index metadata agrees",eq(idx.source,target.source)&&eq(idx.audit,target.audit)&&eq(idx.api,af.get("api").identity)&&eq(idx.types,af.get("types").identity)&&eq(idx.closure,af.get("closure").identity)&&eq(idx.notes,input.author_notes.identity));
  const pub=new Map(P.artifacts.map(a=>[a.identity.computed_git_blob,a.body]));
  for(const r of [input.author_input,input.author_verifier,input.author_checks,input.author_notes,{raw:P.inverse.raw,identity:P.inverse.identity}])pub.set(r.identity.computed_git_blob,r.raw);
  ck("all ten publication records plus index authenticated",idx.publication_rows.length===10&&idx.publication_rows_excluding_this_index===10&&idx.publication_rows.every(r=>pub.has(r.computed_git_blob)&&idok(pub.get(r.computed_git_blob),{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256})));
  ck("no accepted replay or source proof execution",input.operations.new_lean===0&&input.operations.provider_intake===0&&input.operations.ref_changes===0&&input.operations.new_enumeration===0&&input.operations.accepted_replay===0&&input.operations.prior_peer_suites_rerun===0);
  return {schema:"p196-first00-second-incoming-independent-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,failures:0,scope:{new_sources:1,full_public_endpoints:1,full_explicit_arguments:18,prior_selected_terms:191,selected_terms:214,prior_witnesses:16,total_witnesses:20,added_constructor_terms:23,added_witnesses:4,selected_closure_nodes:56,selected_project_edges:83},corrections:[],qualification:"Complete new-wrapper mathematical/source/API/inverse review. The already reviewed191 and full10 supplier proofs are reused unchanged, not rerun. No Lean execution, provider action, accepted proof replay, occurrence, or global exclusion claim.",checks};
}

