function check(api,projection,H,baseCheck){
 const cmp=baseCheck(api,H),pos=new Map(projection.dependency_order.map((m,i)=>[m,i]));
 for(const m of projection.dependency_order)for(const d of projection.complete_import_map[m])if(d!=="Std")cmp.checks.push({id:"dependency-before:"+m+":"+d,pass:pos.has(d)&&pos.get(d)<pos.get(m)});
 for(const s of api.whole_sources.slice(0,2))cmp.checks.push({id:"exact-direct-imports:"+s.module,pass:JSON.stringify([...s.source_text.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(projection.complete_import_map[s.module])});
 cmp.schema="p196-phase76-fifth-ten-low-static-comparison-v1";
 cmp.count=cmp.checks.length;cmp.passed=cmp.checks.filter(x=>x.pass).length;cmp.failed=cmp.checks.filter(x=>!x.pass);return cmp;
}
