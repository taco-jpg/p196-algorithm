function checkGlobalElevenSource433(I,U){
const checks=[],req=(id,pass)=>checks.push({id,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),raw=s=>U.rawIdentity(U.utf8Encode(s,33554432)),e=r=>I.pool[I.roles[r]],b=r=>e(r).body,j=r=>JSON.parse(b(r));
function header(s,n){const a=s.indexOf("theorem "+n),z=s.indexOf(" := by",a);if(a<0||z<a)throw Error("header "+n);return s.slice(a,z);}
function names(s,nat=false){let out=[],d=0,a=-1;for(let k=0;k<s.length;k++){if(s[k]==="("){if(!d)a=k+1;d++;}else if(s[k]===")"){d--;if(!d){const t=s.slice(a,k),q=t.indexOf(":");if(q>=0&&(!nat||t.slice(q+1).trim()==="Nat"))out.push(...t.slice(0,q).trim().split(/\s+/));}}else if(s[k]===":"&&!d)break;}return out;}
function decl(s,n){const m=new RegExp("(^|\\n)(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("decl "+n);const t=s.slice(m.index+(m[1]?1:0)),z=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t);return z?t.slice(0,z.index):t;}
req("schema",I.schema==="p196-root179-global-g1-eleven-direct-source-input-v1");req("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native_pending);
let bytes=0;for(const[g,x]of Object.entries(I.pool)){const r=raw(x.body);bytes+=r.bytes;req("whole:"+g,same(r,x.record)&&r.computed_git_blob===g);}
req("inventory",Object.keys(I.pool).length===27&&I.inventory.bodies===27&&bytes===411797&&bytes===I.inventory.member_bytes);
const s=b("selected_source"),a=b("selected_audit"),ep="global_not_nine_three_nongrowing_without_eleven",h=header(s,ep),old=header(b("global_parent"),"global_not_nine_earlier_history"),nn=["t","ell","W","d","e","g","hCommon","hK3"],last="    (hK3 : K3NotNine t ell W d e g)";
req("selected-source",I.roles.selected_source==="08fc2d9bd4e62fb8e64d8e9595d05acc79f150ef");
req("selected-audit",I.roles.selected_audit==="54ea8d4b336432ef5a77de26281853dff40a08de");
req("exact-original-eight",same(names(h),nn)&&same(names(old),nn)&&h.slice(h.indexOf("\n")+1,h.indexOf(last)+last.length)===old.slice(old.indexOf("\n")+1,old.indexOf(last)+last.length));
req("two-imports",(s.match(/^import /gm)||[]).length===2&&s.includes("import P196.Direct196Nongrowth.IncomingOneEightThirdUpper\n"));
req("one-public-fifteen-private",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^private theorem /gm)||[]).length===15);
req("full-eight-audit",a.includes("example "+h.slice(h.indexOf("(t ell W : Nat)"))+" :=\n  "+ep+"\n    t ell W d e g hCommon hK3"));
const x=a.indexOf("\nexample ",a.indexOf("example ")+1),z=a.indexOf(" :=",x);
req("full-fifteen-audit",same(names(a.slice(x+1,z)),nn.concat(["p","L","hHistory","hEleven","hcU","hcT","hcR"])));
req("full-applied-audit",a.includes("("+ep+"\n    t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR"));
req("two-print-queries",s.includes("#print axioms "+ep)&&a.includes("#print axioms "+ep));

const fragments=[
["whole-parent","have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3\n  refine ⟨hOld,?_⟩"],
["same-inlets","intro p L hHistory hEleven hcU hcT hcR"],
["head-projection","have hHeads := hOld.1.1\n    rw [hEleven,hNextEleven] at hHeads"],
["forward-projection","(hOld.1.2.1 hE0 hE1).1"],
["same-width","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"],
["same-g-map","∀ i, i<L → Q u L i=columnSum g W i"],
["same-profile","(scalar_support_iff _ _ _ _ _ _ _).mp hData"],
["same-third","third_column_data u L hu (by omega) hcU hcT hcR hQEleven"],
["all-six-profile-ports","rw [hU1,hT1,hR1,hUBack,hTBack,hRBack] at hThird"],
["canonical-predecessor","DecimalWidthGrowth.numeric196_width_bounds (t-7)"],
["same-step","rw [show t-7+1=t-6 by omega]"],
["same-number","(step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep"],
["transport-orientation","(hRep i (by omega)).symm.trans (hSame i (by omega))"],
["one-full-six-call","incoming_one_eight_third_upper A N hA hN\n      ((hActualMap 0 (by omega)).trans hU0)\n      ((hActualMap 1 (by omega)).trans hU1)"],
["same-third-upper","rw [hActualMap 2 (by omega)] at hUpper"],
["same-seventeen","Nat.le_antisymm hUpper hBounds.1"],
["same-final-bound","rw [hQMap 2 (by omega)] at hSmall"],
["remove-eleven","scalar_remove_eleven (columnSum g W 1) hResidual.1 hNoEleven"]
];for(const[id,t]of fragments)req(id,s.includes(t));
req("fourteen-retained",h.includes("columnSum g W 1∈[0,2,3,9,14]")&&!h.includes("DoubleLowGuard")&&!h.includes("hPrefix"));
const led=j("manual"),map=j("operand_map"),hist=j("history");
req("fourteen-small-helpers",led.scalar_helpers.length===14&&led.counts.max_scalar_nat_values===6);
for(const q of led.scalar_helpers)req("helper-values:"+q.name,names(decl(s,q.name),true).length===q.nat_values&&q.assessment.length>20);
req("solver-free-assembly",!/\bomega\b/.test(decl(s,"third_eleven_bounds"))&&names(decl(s,"third_eleven_bounds"),true).length===7);
req("twelve-topics",led.topics.length===12);
req("source-map",map.source.computed_git_blob===I.roles.selected_source&&map.audit.computed_git_blob===I.roles.selected_audit&&same(map.audit_binders,[8,15]));
req("incoming-selected-six",I.roles.incoming_core==="cd914f31765dc750e9dfd558a75f8dfd5e1379be"&&I.roles.incoming_audit==="f8ce19971f9b59f213bdf8cf337f76e264cc5974"&&map.incoming.operands.length===6);
req("incoming-exact-width",b("incoming_core").includes("(hN : 3≤N)")&&s.includes("have hN : 3≤N := by omega"));
req("incoming-legacy-matches",e("incoming_legacy").record.bytes===5463&&e("incoming_legacy").record.sha256==="f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6");
req("legacy-six-publics",(b("incoming_legacy").match(/^theorem /gm)||[]).length===6);
req("source-unchanged",hist.source_changes_after_first_publication.length===0);
req("old-failure-retained",I.roles.old_failure_provenance==="99ac94bbed84308d699dcb4c1ab7b217347e4603");
req("no-replay",["ancestor_gates","lean","native","finite_search","provider_original","ref_mutation"].every(k=>hist.actions[k]===0));

const inv=j("construction");req("inverse-counts",same(inv.counts,{pairs:2,stages:2,positions:2,complete_bodies:3}));
for(const[g,t]of Object.entries(inv.pool))req("inverse-body:"+g,same(raw(t.body),t.record)&&g===t.record.computed_git_blob);
for(const q of inv.pairs){let cur=inv.pool[q.before].body;req("new-file:"+q.id,q.before_exists===false&&q.after_exists===true);
for(const st of q.stages){for(const sp of st.spans){req("remove:"+q.id,cur.slice(sp.position,sp.position+sp.remove.length)===sp.remove);cur=cur.slice(0,sp.position)+sp.insert+cur.slice(sp.position+sp.remove.length);}req("forward:"+q.id,cur===inv.pool[st.after].body);}
req("selected:"+q.id,cur===b(q.id==="source"?"selected_source":"selected_audit"));
for(const st of [...q.stages].reverse()){for(const sp of [...st.spans].reverse()){req("insert:"+q.id,cur.slice(sp.position,sp.position+sp.insert.length)===sp.insert);cur=cur.slice(0,sp.position)+sp.remove+cur.slice(sp.position+sp.insert.length);}req("reverse:"+q.id,cur===inv.pool[st.before].body);}
req("absent:"+q.id,cur===""&&q.inverse.restore_absence&&q.inverse.restore_complete_before_body);}
const failed=checks.filter(x=>!x.pass);return{schema:"p196-root179-global-g1-eleven-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_ONLY",checks,failed,manual_topics:12,native:0,ancestor_replays:0,source:e("selected_source").record,audit:e("selected_audit").record,check_count:checks.length};
}
