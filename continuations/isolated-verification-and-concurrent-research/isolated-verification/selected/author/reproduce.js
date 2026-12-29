return function reproduce(SOURCE,H,PREDECESSOR_TEXT) {
  if(H.pin(PREDECESSOR_TEXT).git_blob !== 'd1f4c4e4db5adf6e863d1e8b56db04287d029f59')throw Error('Exact rejected predecessor required');
  const names=["policy.py","supervisor.py","runtime.py","test_wrapper.py","driver.py","subjects.json","runtime-provenance.json","checker-source.json","manifest.json","workflow.yml","contract.json","recipe.json","render.js","correspondence.json","seed-proof.json","Root-adoption.json","physical-peer.json","history.json","actions.json","Root-SOURCE.json","Root-INPUT.json","Root-AUTHORITY.json"];
  const have=new Map(SOURCE.records.map(r=>[r.path,r]));const records={};
  for(const name of names){const r=have.get(name);if(!r||JSON.stringify(H.pin(r.body))!==JSON.stringify(r.identity))throw Error('Whole input '+name);records[name]=r;}
  const checker=have.get('author/check.js');if(!checker||JSON.stringify(H.pin(checker.body))!==JSON.stringify(checker.identity))throw Error('Whole checker');
  return new Function(checker.body)()({records,predecessor:JSON.parse(PREDECESSOR_TEXT)},H);
};
