// pruvo-canon for Xerces-C: the differential-fuzzing contract (plan §5.2, step 1).
//
// Reads one document per line on stdin, as hexadecimal bytes (two digits per byte, no
// separators), and writes one line per document:
//   ok<TAB><the canonical form as hexadecimal UTF-8 bytes>
//   reject<TAB><Xerces-C's first error message>
// The canonical form is decision 0013's: James Clark's first form, without the PIs of the
// DTD (ledger 0033), names as written, attributes and namespace declarations sorted by name.
//
// Configuration: SAX2, namespaces on, namespace declarations reported as attributes
// (namespace-prefixes), no validation, no external DTD or entity loaded. An error or fatal
// error rejects; a warning does not. Not verified; part of the oracle (AGENTS.md).
#include <xercesc/framework/MemBufInputSource.hpp>
#include <xercesc/sax/SAXParseException.hpp>
#include <xercesc/sax2/Attributes.hpp>
#include <xercesc/sax2/DefaultHandler.hpp>
#include <xercesc/sax2/SAX2XMLReader.hpp>
#include <xercesc/sax2/XMLReaderFactory.hpp>
#include <xercesc/util/PlatformUtils.hpp>
#include <xercesc/util/TransService.hpp>
#include <xercesc/util/XMLUni.hpp>

#include <algorithm>
#include <cstdio>
#include <iostream>
#include <memory>
#include <string>
#include <utility>
#include <vector>

using namespace xercesc;

static std::string utf8(const XMLCh *s) {
    if (!s) return std::string();
    TranscodeToStr t(s, "UTF-8");
    return std::string(reinterpret_cast<const char *>(t.str()), t.length());
}

// Decision 0013, point 1: & < > " tab LF CR escaped; everything else as itself.
static void esc(std::string &o, const std::string &s) {
    for (char c : s) {
        switch (c) {
        case '&': o += "&amp;"; break;
        case '<': o += "&lt;"; break;
        case '>': o += "&gt;"; break;
        case '"': o += "&quot;"; break;
        case '\t': o += "&#9;"; break;
        case '\n': o += "&#10;"; break;
        case '\r': o += "&#13;"; break;
        default: o += c;
        }
    }
}

class Canon : public DefaultHandler {
  public:
    std::string out, first_error;
    bool in_dtd = false;

    void startElement(const XMLCh *, const XMLCh *, const XMLCh *qname,
                      const Attributes &atts) override {
        std::vector<std::pair<std::string, std::string>> all;
        for (XMLSize_t i = 0; i < atts.getLength(); i++)
            all.emplace_back(utf8(atts.getQName(i)), utf8(atts.getValue(i)));
        // UTF-8 byte order is code point order (decision 0013, point 2).
        std::sort(all.begin(), all.end());
        out += "<" + utf8(qname);
        for (auto &a : all) {
            out += " " + a.first + "=\"";
            esc(out, a.second);
            out += "\"";
        }
        out += ">";
    }
    void endElement(const XMLCh *, const XMLCh *, const XMLCh *qname) override {
        out += "</" + utf8(qname) + ">";
    }
    void characters(const XMLCh *chars, const XMLSize_t length) override {
        std::vector<XMLCh> z(chars, chars + length);
        z.push_back(0);
        esc(out, utf8(z.data()));
    }
    void ignorableWhitespace(const XMLCh *chars, const XMLSize_t length) override {
        characters(chars, length);
    }
    void processingInstruction(const XMLCh *target, const XMLCh *data) override {
        if (in_dtd) return; // the model has no PIs of the DTD (ledger 0033)
        out += "<?" + utf8(target) + " " + utf8(data) + "?>";
    }
    void startDTD(const XMLCh *, const XMLCh *, const XMLCh *) override { in_dtd = true; }
    void endDTD() override { in_dtd = false; }

    void error(const SAXParseException &e) override { note(e); }
    void fatalError(const SAXParseException &e) override {
        note(e);
        throw e;
    }
    void warning(const SAXParseException &) override {}

  private:
    void note(const SAXParseException &e) {
        if (first_error.empty()) {
            // Printable ASCII only, so a message is one line of the response whatever it
            // quotes (a CR, U+2028).
            for (unsigned char c : utf8(e.getMessage()))
                first_error += (c >= 0x20 && c < 0x7f) ? static_cast<char>(c) : (c >= 0x80 ? '?' : ' ');
            if (first_error.empty()) first_error = "error";
        }
    }
};

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

int main() {
    XMLPlatformUtils::Initialize();
    {
        std::string line;
        while (std::getline(std::cin, line)) {
            while (!line.empty() && (line.back() == '\r' || line.back() == '\n')) line.pop_back();
            std::string doc;
            for (size_t i = 0; i + 1 < line.size(); i += 2) {
                int hi = hexval(line[i]), lo = hexval(line[i + 1]);
                if (hi < 0 || lo < 0) {
                    std::cerr << "bad hex input\n";
                    return 2;
                }
                doc += static_cast<char>(hi * 16 + lo);
            }
            std::unique_ptr<SAX2XMLReader> r(XMLReaderFactory::createXMLReader());
            r->setFeature(XMLUni::fgSAX2CoreNameSpaces, true);
            r->setFeature(XMLUni::fgSAX2CoreNameSpacePrefixes, true);
            r->setFeature(XMLUni::fgSAX2CoreValidation, false);
            r->setFeature(XMLUni::fgXercesLoadExternalDTD, false);
            r->setFeature(XMLUni::fgXercesDisableDefaultEntityResolution, true);
            Canon h;
            r->setContentHandler(&h);
            r->setErrorHandler(&h);
            r->setLexicalHandler(&h);
            MemBufInputSource in(reinterpret_cast<const XMLByte *>(doc.data()), doc.size(),
                                 "doc");
            try {
                r->parse(in);
            } catch (const SAXParseException &) {
            } catch (...) {
                if (h.first_error.empty()) h.first_error = "exception";
            }
            if (!h.first_error.empty()) {
                std::printf("reject\t%s\n", h.first_error.c_str());
            } else {
                std::printf("ok\t");
                for (unsigned char c : h.out) std::printf("%02x", c);
                std::printf("\n");
            }
            std::fflush(stdout);
        }
    }
    XMLPlatformUtils::Terminate();
    return 0;
}
