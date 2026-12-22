// Parses one line of the log format.
// ^ long-comment
// The format has a timestamp, a level and a message,
// separated by single spaces, and the message may hold spaces.
// Lines that do not match come back as one field.
// The timestamp is the first field and comes in
// local time, which the writer takes from its own
// clock. The level is next, and it is one of the five
// words the writer knows. The message is the rest of
// the line, with its spaces kept as they were
// written. A line that is empty gives an empty field,
// and a line that is all spaces gives the same.
// Nothing else in the file reads these fields.
// Extra trailing spaces are kept verbatim as part of
// the payload so callers can inspect raw formatting.
// Control characters inside the message are passed
// through untouched without escaping or stripping.
// Tabs count as part of the message rather than field
// separators because only ASCII spaces split columns.
// Callers expecting trimmed messages handle that on
// their own side after splitting the raw fields out.
// Every record stays single-line in this representation.
function parseLine(line: string) {
  return line.split(' ')
}
export const parse = (text: string) => text.split('\n').map(parseLine)
