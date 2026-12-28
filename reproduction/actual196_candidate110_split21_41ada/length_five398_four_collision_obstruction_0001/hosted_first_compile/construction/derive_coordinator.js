function deriveFourCutCoordinator(state,donor,derive,H) {
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files,old=JSON.parse(donor["metadata/current_construction_config.json"].raw);
 const mappedOldEndpoints=old.endpoints.map(x=>x.replaceAll(old.name,c.name));
 const changes=[...s.generic_edits_by_path["run_first_compile.py"],
 {from:donor["plan.json"].pin.sha256,to:f["plan.json"].pin.sha256,count:1},
 {from:"fresh two-endpoint audit",to:"fresh five-endpoint audit",count:1},
 {from:"review['endpoint_count'] == 2",to:"review['endpoint_count'] == 5",count:1},
 {from:"len(parent_inventory['files']) == 18",to:"len(parent_inventory['files']) == 22",count:1},
 {from:"Eighteen exact published current repair-source custody inputs",to:"Twenty-two exact published current mathematical-source custody inputs",count:1},
 {from:"audit of the two exact endpoints",to:"audit of the five exact endpoints",count:1},
 {from:"plan['endpoint_count'] == 2",to:"plan['endpoint_count'] == 5",count:1},
 {from:JSON.stringify(mappedOldEndpoints),to:JSON.stringify(c.endpoints),count:1},
 {from:"official['fresh_endpoint_audits'] == 2",to:"official['fresh_endpoint_audits'] == 5",count:1},
 {from:"'fresh_endpoint_audits': 2",to:"'fresh_endpoint_audits': 5",count:1}];
 const out=derive(donor["run_first_compile.py"].raw,"run_first_compile.py",changes,H);
 out.derivation.donor_commit=c.donor.commit;f["run_first_compile.py"]={raw:out.raw,pin:out.pin};s.derivations.push(out.derivation);
 for(const d of s.derivations){d.donor_commit=c.donor.commit;d.subject_executed=false;}
 s.program_paths=s.derivations.map(x=>x.path);s.source_program_evaluations=0;return s;
}
return deriveFourCutCoordinator;