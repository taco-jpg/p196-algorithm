const m=JSON.parse(read("input_manifest.json"));
return {integrity:read(m.integrity),subjects:m.subjects.map(s=>({
 spec:s.spec,
 original:{source:read(s.original.source),audit:read(s.original.audit),plan:read(s.original.plan)},
 selected:{source:read(s.selected.source),audit:read(s.selected.audit),plan:read(s.selected.plan),edits:JSON.parse(read(s.selected.edits)).source_audit_edits},
 parentSource:read(s.parentSource),peerMap:read(s.peerMap),peerReport:read(s.peerReport),peerInputs:s.peerInputs?read(s.peerInputs):""
}))};