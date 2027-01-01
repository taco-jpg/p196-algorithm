function reviewParityCurrentOverlay(overlay,closure,providers,subject,H){
const Q=[],ck=(name,pass)=>Q.push({name,pass:!!pass}),g=overlay.graphs.find(x=>x.name==="parity");
ck("API pin",H.equal(g.api,subject.API));ck("closure pin",H.equal(g.closure,subject.closure));ck("76/75/1 graph counts",g.modules===76&&g.existing===75&&g.fresh===1&&g.rows.length===76);
for(const r of g.rows){const node=closure.nodes.find(x=>x.module===r.module);ck("closure source "+r.module,!!node&&H.equal(node.source,r.source));if(r.module===subject.module){ck("own fresh source",H.equal(r.source,subject.source)&&r.qualification==="FRESH_SAME_COHORT_SOURCE_NOT_YET_QUALIFIED");}else{const q=providers.find(x=>x.module===r.module);ck("existing source/object "+r.module,!!q&&H.equal(q.source,r.source)&&H.equal(q.object,r.object));}}
return{schema:"P196_PARITY_CURRENT106_OVERLAY_CHECKS_V1",comparisons:Q.length,findings:Q.filter(x=>!x.pass),checks:Q};
}