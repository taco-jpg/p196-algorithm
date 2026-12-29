return function(SOURCE,INDEX,REC,HISTORY,MATH){
const get=n=>JSON.parse(REC[n].text);
return{S:JSON.parse(SOURCE.text),N:JSON.parse(INDEX.text),G:HISTORY,R:get("sources/origin-map.json"),O:get("sources/typed-overlay.json"),B:get("inputs/body-custody-index.json"),BASE:get("inputs/canonical-base-context.json"),PRIOR:get("inputs/prior-main34-routing.json"),LEAVES:get("inputs/canonical-selected-paths.json"),A:get("originals/acceptance-through015.json"),J:get("originals/pending-native017-config.json"),PAIR:get("correspondence/subject-guide.json"),REC,MATH,source_text:SOURCE.text};
};