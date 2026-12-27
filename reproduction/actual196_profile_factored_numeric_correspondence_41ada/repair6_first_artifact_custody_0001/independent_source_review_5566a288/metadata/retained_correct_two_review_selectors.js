function correctedSourceSelectors(files) {
 const py=files["collect_custody.py"].raw,span=files["review_consumer_selectors.json"].value.exact_source_span;
 const expected=files["review_request.json"].value.all_consumed_fields;
 const names=[...span.matchAll(/"([a-z0-9_]+)"\s*:/g)].map(m=>m[1]);
 return [
 {id:"consumer/28_exact_names",pass:JSON.stringify(names)===JSON.stringify(expected)&&names.length===28,expected,observed:names,resolves:"checks/source_data_initial.json:consumer/28_exact_names"},
 {id:"collector/no_subject_execution_primitive",pass:!/(?:^|[^\w.])(?:exec|eval|compile|__import__)\s*\(|\bsubprocess\b|\bos\.system\s*\(/m.test(py),resolves:"checks/source_data_initial.json:collector/no_subject_execution_primitive"}
 ];
}
return correctedSourceSelectors;