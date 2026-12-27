function verifyNN22NilRepairConsumerFields(review,request) {
 const checks=Object.entries(request.required_fields).map(([field,expected])=>({field,expected,actual:review[field],pass:JSON.stringify(review[field])===JSON.stringify(expected)}));
 return {schema:"p196.nn22.nil_repair.current_consumer_checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
