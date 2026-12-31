export function reviewCoupledFifths(I,pin,enumerate){
 const checks=[],need=(id,ok)=>checks.push({id,ok:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=JSON.parse(I.packet_body),F=I.files,S=F["BFiveOneFifteenFourteenFifth.lean"],T=F["BTenThreeElevenNineFifth.lean"];
 const clean=s=>s.replace(/\s+/g,"");
 const field=(r,k)=>r[k]||r[k==="blob"?"git_blob":k];
 const eqPin=(body,r)=>{const p=pin(body);return p.bytes===r.bytes&&p.sha256===r.sha256&&p.blob===field(r,"blob");};
 need("packet_identity",pin(I.packet_body).blob==="99c8dce08dc23fd0ca3b224b39080ba2b8a66615");
 for(const [name,body] of Object.entries(F))need("bound_body."+name,eqPin(body,M.files.find(r=>r.relative_path===name)));
 need("core_selected",pin(S).blob==="17f49ab6e78d42efa6c149cbf9bdfce16b6f614e");
 need("thin_selected",pin(T).blob==="d3db2eada63af6d9bbc83a5d01245a48036697e2");
 const oldest=S.slice(S.indexOf("private theorem oldest_fifth_choices"),S.indexOf("private theorem coupled_fifth_gap"));
 const coupled=S.slice(S.indexOf("private theorem coupled_fifth_gap"),S.indexOf("theorem previous_five_one_fifteen_fourteen_fifth"));
 const oldestHeader=oldest.split(":= by")[0],coupledHeader=coupled.split(":= by")[0];
 need("oldest_g_is_unbounded_Nat",oldestHeader.includes("(E c f g V : Nat)")&&!/g\s*(?:<|≤)/.test(oldestHeader));
 need("oldest_exact_reverse_and_emission",clean(oldestHeader).includes(clean("(reverse : f=(E+g)/10)"))&&clean(oldestHeader).includes(clean("(emission : V=(E+c)%10+(9+9*c+f)%10)")));
 need("oldest_exact_conclusion",clean(oldestHeader).endsWith(clean("(V=9 ∧ E=9*f) ∨ (c=1 ∧ f=0 ∧ E=9 ∧ g=0 ∧ V=8) :").slice(0,-1))||clean(oldestHeader).endsWith(clean("(V=9 ∧ E=9*f) ∨ (c=1 ∧ f=0 ∧ E=9 ∧ g=0 ∧ V=8)")));
 need("coupled_g_is_unbounded_Nat",coupledHeader.includes("(E c f g V h U k X : Nat)")&&!/g\s*(?:<|≤)/.test(coupledHeader));
 for(const fragment of ["(reverseW : f=(E+g)/10)","(emissionW : V=(E+c)%10+(9+9*c+f)%10)","(reverseV : 0=(V+h)/10)","(emissionV : U=(V+1)%10+(V+h)%10)","(reverseU : 1=(U+k)/10)","(emissionU : X=U%10+(U+k)%10)"])need("coupled_equation."+fragment,clean(coupledHeader).includes(clean(fragment)));
 const bindings=JSON.parse(F["accepted_api_bindings.json"]);
 for(const a of bindings){need("accepted_source_pin."+a.name,eqPin(I.inherited_api_sources[a.module],a.source_pin));need("accepted_declaration."+a.name,I.inherited_api_sources[a.module].includes(a.declaration));}
 const r=enumerate();
 need("oldest_full_domain_rows",r.oldest.length===31);
 need("oldest_physical_domain_rows",r.oldest.filter(x=>x.physical_g).length===6);
 need("coupled_full_domain_rows",r.coupled.length===34);
 need("coupled_physical_domain_rows",r.coupled.filter(x=>x.physical_g).length===9);
 need("all_five_outputs",same(r.summary.outputs,[9,14,15,16,17]));
 need("all_five_physical_outputs",same(r.summary.physical_outputs,[9,14,15,16,17]));
 need("neutral_nine_f1_retained",r.coupled.some(x=>x.E===9&&x.c===1&&x.f===1&&x.g===1&&x.X===9));
 for(let i=0;i<r.oldest.length;i++){const x=r.oldest[i];need("oldest_profile."+i,(x.V===9&&x.E===9*x.f)||(x.c===1&&x.f===0&&x.E===9&&x.g===0&&x.V===8));}
 for(let i=0;i<r.coupled.length;i++){const x=r.coupled[i];need("coupled_profile."+i,x.f===Math.floor((x.E+x.g)/10)&&x.V===(x.E+x.c)%10+(9+9*x.c+x.f)%10&&Math.floor((x.V+x.h)/10)===0&&x.U===(x.V+1)%10+(x.V+x.h)%10&&Math.floor((x.U+x.k)/10)===1&&x.X===x.U%10+(x.U+x.k)%10&&(x.X===9||(14<=x.X&&x.X<=17)));}
 need("no_counterexamples",r.counterexamples.length===0);
 need("thin_unique_profile",same(r.thin,[{source:9,far5:0,low5:1,current:9}]));
 for(const [id,fragment] of [
 ["thin_same_predecessor","(t-1) R r canR source"],
 ["thin_reverse_far4","rw [show R-1-4=R-5 by omega,far4] at reverse"],
 ["thin_rejects_only_large","rcases gap with nine | large"],
 ["thin_far5","have far5 : carry (columnSum r R) (R-5)=0"],
 ["thin_low5","simpa only [fifthR,low4] using forward"],
 ["thin_same_current_map","simpa only [maps 4 (by omega),fifthR,low4,"],
 ["thin_physical_cut","(columnSum r R) R 4 1 0 zero low5 far5"]
 ])need(id,T.includes(fragment));
 return {schema:"p196.51514-coupled-fifth.bounded-checks.v1",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,scalar:r,native_actions:0,provider_replays:0,whole_source_peer_claimed:false};
}
