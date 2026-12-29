
const get=path=>load("collector-update:source:record:"+path).text;
const replaceOne=(s,a,b)=>{if(s.split(a).length!==2)throw Error("nonunique replacement");return s.replace(a,b);};
const parent="967017e7d603d287f13bd6fe2b1be6b1aba20c4b";
let helper=get("source/collect_native_zip.py");
helper=replaceOne(helper,'PARENT = "682d49d01b369983335b0ed353319161e884b9f0"','PARENT = "'+parent+'"');
helper=replaceOne(helper,'and event.get("created") is True','and event.get("created") is False\n                and event.get("before") == PARENT');
helper=replaceOne(helper,'"FIRST_PUSH_CONTEXT"','"EXPECTED_HEAD_UPDATE_CONTEXT"');
let workflow=get("source/original-evidence-custody.yml");
workflow=replaceOne(workflow,"github.event.created == true","github.event.created == false && github.event.before == '"+parent+"'");
let rendered=load("collector-update:old-workflow").text;
rendered=replaceOne(rendered,"github.event.created == true","github.event.created == false && github.event.before == '"+parent+"'");
workflow=replaceOne(workflow,'assert request["control_parent"] == "682d49d01b369983335b0ed353319161e884b9f0"','assert request["control_parent"] == "'+parent+'"');
rendered=replaceOne(rendered,'assert request["control_parent"] == "682d49d01b369983335b0ed353319161e884b9f0"','assert request["control_parent"] == "'+parent+'"');
let tests=get("source/test_original_custody.py");
tests=replaceOne(tests,'\n\ndef fixture_zip(sizes):',load("collector-update:fixture-helpers-draft")+'\n\ndef fixture_zip(sizes):');
tests=replaceOne(tests,'\n    def test_09_retention_expiry_reserves_job_delay_and_rounding(self):',
 load("collector-update:fixture-extension-draft")+'\n    def test_09_retention_expiry_reserves_job_delay_and_rounding(self):');
const bodies={
 "source/collect_native_zip.py":helper,
 "source/original-evidence-custody.yml":workflow,
 "source/test_original_custody.py":tests,
 "derived/exact-terminal-workflow.yml":rendered
};
for(const [path,text]of Object.entries(bodies)) store("collector-update:current:"+path,{identity:H.pin(text),text});
return Object.fromEntries(Object.entries(bodies).map(([path,text])=>[path,H.pin(text)]));
