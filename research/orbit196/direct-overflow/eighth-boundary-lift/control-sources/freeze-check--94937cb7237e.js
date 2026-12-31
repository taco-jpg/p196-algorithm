return function(F,H){
 const out=[],J=k=>JSON.parse(F[k].body),p=k=>F[k].pin,canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ck=(n,v)=>out.push({name:n,pass:!!v});
 function rp(x,a,b){if(!x||typeof x!=="object")return x;if(x.git_blob===a.git_blob&&x.bytes===a.bytes&&x.sha256===a.sha256&&Object.keys(x).length===3)return b;return Array.isArray(x)?x.map(v=>rp(v,a,b)):Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rp(v,a,b)]));}
 for(const[k,v]of Object.entries(F))ck("input "+k,eq(H.pin(v.body),v.pin));
 let g=J("guard");g.status=J("old_guard").status;g.execution_authorized=false;ck("exact guard inverse",eq(g,J("old_guard")));
 let c=rp(J("config"),p("guard"),p("old_guard"));c.status=J("old_config").status;c.execution_authorized=false;ck("exact config inverse",eq(c,J("old_config")));
 let m=rp(rp(J("map"),p("guard"),p("old_guard")),p("config"),p("old_config"));m.status=J("old_map").status;ck("exact map inverse",eq(m,J("old_map")));
 let q=J("plan");for(const[k,o]of [["guard","old_guard"],["config","old_config"],["map","old_map"]])q=rp(q,p(k),p(o));q.status=J("old_plan").status;q.fresh.status=J("old_plan").fresh.status;q.execution.authorized=false;ck("exact plan inverse",eq(q,J("old_plan")));
 ck("controller exact pin-only inverse",F.controller.body.replace("PLAN_PIN="+JSON.stringify(p("plan")),"PLAN_PIN="+JSON.stringify(p("old_plan")))===F.old_controller.body);
 ck("workflow exact pin-only inverse",F.workflow.body.replace("CONTROLLER_PIN="+JSON.stringify(p("controller")),"CONTROLLER_PIN="+JSON.stringify(p("old_controller")))===F.old_workflow.body);
 const G=J("guard"),C=J("config"),M=J("map"),P=J("plan");
 ck("selected authorization",G.execution_authorized&&C.execution_authorized&&P.execution.authorized);
 ck("all statuses",G.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&C.status==="ROOT_FROZEN_THREE_PROVIDER_SINGLETON"&&P.status==="ROOT_FROZEN_HOSTED24C2D9_THREE_PROVIDER"&&P.fresh.status==="ROOT_SELECTED_EIGHTH_BOUNDARY_THREE_PROVIDER");
 ck("source unchanged",P.source_git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d");
 ck("86 paths",M.files.length===86&&P.fresh.files.length===86&&new Set(M.files.map(x=>x.path)).size===86);
 for(const r of M.files)ck("final row "+r.path,eq(r,P.fresh.files.find(x=>x.path===r.path)));
 for(const[k,n]of [["guard","guard"],["config","config"],["map","input_map"]])ck("fresh pin "+k,eq(P.fresh[n],p(k)));
 return{schema:"P196_ROOT972_GENERIC24_FREEZE_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};