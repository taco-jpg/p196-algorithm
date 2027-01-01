function checkGuard33Freeze(H, base, frozen, history, iface) {
  const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ck("five permitted fields exact",eq(history.permitted_fields,iface.root_freeze.permitted_fields)&&history.permitted_fields.length===5);
  ck("interface pin exact",eq(history.interface,H.textPin(base.interface)));
  for(const k of ["authority","controller","workflow"]) {
    ck(k+" before identity",eq(H.textPin(history[k].before_utf8),history[k].before));
    ck(k+" after identity",eq(H.textPin(history[k].after_utf8),history[k].after));
    ck(k+" original bytes",base[k]===history[k].before_utf8);
    ck(k+" frozen bytes",frozen[k]===history[k].after_utf8);
  }
  const oldA=JSON.parse(base.authority),newA=JSON.parse(frozen.authority);
  ck("authority disabled status",oldA.status==="DISABLED_REVIEW_REQUIRED"&&oldA.execution_authorized===false);
  ck("authority frozen status",newA.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&newA.execution_authorized===true);
  const expectedA={...oldA,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true};
  ck("authority only two fields",eq(expectedA,newA));
  let expectedARaw=base.authority.replace('"status": "DISABLED_REVIEW_REQUIRED"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace('"execution_authorized": false','"execution_authorized": true');
  ck("authority exact literal forward",expectedARaw===frozen.authority);
  ck("authority exact literal reverse",frozen.authority.replace('"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','"status": "DISABLED_REVIEW_REQUIRED"').replace('"execution_authorized": true','"execution_authorized": false')===base.authority);
  const line=(s,k)=>s.split("\n").filter(x=>new RegExp("^\\s*"+k+"=").test(x));
  const swap=(s,k,value)=>{const a=line(s,k);ck(k+" unique original assignment",a.length===1);return s.replace(a[0],a[0].slice(0,a[0].indexOf("=")+1)+JSON.stringify(value));};
  let expectedC=swap(base.controller,"PLAN_STATUS","ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
  expectedC=swap(expectedC,"AUTHORITY_PIN",H.textPin(frozen.authority));
  ck("controller only two assignments",expectedC===frozen.controller);
  let expectedW=swap(base.workflow,"CONTROLLER_PIN",H.textPin(frozen.controller));
  ck("workflow only one assignment",expectedW===frozen.workflow);
  for(const k of ["PLAN_STATUS","AUTHORITY_PIN"]) {
    const a=line(base.controller,k),b=line(frozen.controller,k);
    ck(k+" unique frozen assignment",b.length===1);
    expectedC=expectedC.replace(b[0],a[0]);
  }
  ck("controller exact reverse",expectedC===base.controller);
  ck("workflow exact reverse",frozen.workflow.replace(line(frozen.workflow,"CONTROLLER_PIN")[0],line(base.workflow,"CONTROLLER_PIN")[0])===base.workflow);
  ck("manifest unchanged",eq(history.manifest,newA.manifest));
  ck("selection unchanged",eq(history.selection,newA.selection));
  ck("reported other mutations zero",history.other_mutations===0);
  ck("no source entry or activation",history.source_entries===0&&history.activation_created===false&&history.original_endpoints_acquired===0);
  ck("current temp writer and reader literal",frozen.workflow.includes("original-guard33-controller.py")&&frozen.controller.includes('original-guard33-ACTIVATE.json'));
  return {schema:"P196_GUARD33_BOUNDED_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}