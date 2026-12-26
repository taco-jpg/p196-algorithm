function buildNative15Collector(inputs, baseline) {
  const span = (a, b) => {
    const i = baseline.source.indexOf(a), j = baseline.source.indexOf(b, i + 1);
    if (i < 0 || j < 0) throw Error("Missing exact baseline span: " + a);
    return baseline.source.slice(i, j);
  };
  let utilities = span("def check(", "def preflight(");
  const oldMetadata = '            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/jobs/" + str(ORIGINAL_JOB),\n                "/actions/artifacts/" + str(ORIGINAL_ARTIFACT)}\n';
  const newMetadata = '            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100",\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"}\n';
  if (utilities.split(oldMetadata).length !== 2) throw Error("Metadata delta occurrence");
  utilities = utilities.replace(oldMetadata, newMetadata);
  let publisher = span("class DetachedPublisher:", "def publish_custody(");
  const oldMessage = "DATA only: preserve exact successful Twenty/Nineteen original 51935118968 attempt 1";
  const newMessage = "DATA only: preserve Native15 original 51948832002 attempt 1 without theorem admission";
  if (publisher.split(oldMessage).length !== 2) throw Error("Publisher message delta occurrence");
  publisher = publisher.replace(oldMessage, newMessage);
  const sections = inputs.sections;
  const source = sections.header + utilities + sections.preflight
    + span("def archive_inventory(", "def runtime_guard(")
    + sections.interpret + publisher + sections.publication;
  let workflow = baseline.workflow;
  for (const row of inputs.workflow_deltas) {
    if (workflow.split(row.before).length - 1 !== row.count) throw Error("Workflow delta count");
    workflow = workflow.split(row.before).join(row.after);
  }
  return {source, workflow};
}
